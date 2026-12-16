"""Sum of divisors for up to 128 integers below 2^62.

Pipeline: extract prime factors up to 1000 with one gcd against their
product, recognise perfect squares with isqrt, test primality with the
Baillie-PSW test (strong Miller-Rabin base 2 plus a strong Lucas test,
verified deterministic below 2^64), and split the remaining composites
with Pollard's rho in Brent's form.  Rho runs first on each number alone
up to a step cap; the survivors, which are the hard ones, are then
paired and advanced together through a product modulus (one big-integer
step moves both walkers), re-pairing the survivors at larger caps so
hard numbers end up sharing steps with each other.  A polynomial that
closes without a factor is retried with the next constant.
"""

import os
from math import gcd, isqrt, prod


def _primes_upto(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, isqrt(limit) + 1):
        if sieve[i]:
            sieve[i * i :: i] = b"\x00" * len(sieve[i * i :: i])
    return [i for i, v in enumerate(sieve) if v]


PRIMES = _primes_upto(1000)
PRIMORIAL = prod(PRIMES)


def _jacobi(a, n):
    a %= n
    t = 1
    while a:
        tz = (a & -a).bit_length() - 1
        if tz:
            a >>= tz
            if tz & 1 and n % 8 in (3, 5):
                t = -t
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            t = -t
        a %= n
    return t if n == 1 else 0


def _strong_lucas(n):
    # Selfridge parameters: D = 5, -7, 9, -11, ... first with Jacobi -1.
    d_param = 5
    while True:
        j = _jacobi(d_param, n)
        if j == -1:
            break
        if j == 0:
            return abs(d_param) == n
        d_param = -(d_param + 2) if d_param > 0 else -(d_param - 2)
    q_param = (1 - d_param) // 4
    d = n + 1
    s = (d & -d).bit_length() - 1
    d >>= s
    # Lucas sequences U_d, V_d with P = 1, tracking Q^d.
    u = 1
    v = 1
    qk = q_param % n
    for bit in bin(d)[3:]:
        u = u * v % n
        v = (v * v - 2 * qk) % n
        qk = qk * qk % n
        if bit == "1":
            t = u + v
            if t & 1:
                t += n
            u_next = t // 2
            if u_next >= n:
                u_next -= n
            t = d_param * u + v
            if t & 1:
                t += n
            v = (t // 2) % n
            u = u_next
            qk = qk * q_param % n
    if u == 0 or v == 0:
        return True
    for _ in range(s - 1):
        v = (v * v - 2 * qk) % n
        if v == 0:
            return True
        qk = qk * qk % n
    return False


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d = n - 1
    s = (d & -d).bit_length() - 1
    d >>= s
    x = pow(2, d, n)
    if x != 1 and x != n - 1:
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    r = isqrt(n)
    if r * r == n:
        return False
    return _strong_lucas(n)


def _crt_pair(a1, n1, a2, n2):
    """x = a1 (mod n1), x = a2 (mod n2); the system is consistent."""
    g = gcd(n1, n2)
    if g == 1:
        t = ((a2 - a1) * pow(n1, -1, n2)) % n2
    else:
        t = (((a2 - a1) // g) * pow(n1 // g, -1, n2 // g)) % (n2 // g)
    return a1 + n1 * t


def _brent_run(states, cap_r):
    """Run Brent's rho on 1 or 2 states sharing constant c and phase r.

    A state is [index, n, c, x, y, r] with x, y the walker's residues
    mod n at a phase boundary.  Returns (results, survivors): results
    maps index to a proper factor, or None when this polynomial failed;
    survivors are states stopped at the phase cap, ready to resume.
    """
    c = states[0][2]
    r = states[0][5]
    if len(states) == 2:
        modulus = states[0][1] * states[1][1]
        x = _crt_pair(states[0][3], states[0][1], states[1][3], states[1][1])
        y = _crt_pair(states[0][4], states[0][1], states[1][4], states[1][1])
    else:
        modulus = states[0][1]
        x = states[0][3]
        y = states[0][4]
    pending = list(states)
    results = {}
    while pending and (cap_r is None or r <= cap_r):
        x = y
        for _ in range(r):
            y = (y * y + c) % modulus
        k = 0
        q = 1
        while k < r and pending:
            ys = y
            block = 256 if r - k >= 256 else r - k
            done = 0
            while done < block:
                if block - done >= 4:
                    y = (y * y + c) % modulus
                    q *= x - y
                    y = (y * y + c) % modulus
                    q *= x - y
                    y = (y * y + c) % modulus
                    q *= x - y
                    y = (y * y + c) % modulus
                    q *= x - y
                    q %= modulus
                    done += 4
                else:
                    y = (y * y + c) % modulus
                    q = q * (x - y) % modulus
                    done += 1
            if gcd(q, modulus) > 1:
                solved = []
                for st in pending:
                    n = st[1]
                    g = gcd(q, n)
                    if g == 1:
                        continue
                    if g < n:
                        results[st[0]] = g
                    else:
                        # Backtrack this block alone to isolate a factor.
                        xi = x % n
                        yi = ys % n
                        gg = 1
                        for _ in range(block + 1):
                            yi = (yi * yi + c) % n
                            gg = gcd(xi - yi, n)
                            if gg > 1:
                                break
                        results[st[0]] = gg if 1 < gg < n else None
                    solved.append(st)
                if solved:
                    pending = [st for st in pending if st not in solved]
                    if pending:
                        modulus = prod(st[1] for st in pending)
                        x %= modulus
                        y %= modulus
                        q = 1
            k += block
        r *= 2
    for st in pending:
        st[3] = x % st[1]
        st[4] = y % st[1]
        st[5] = r
    return results, pending


def _pollard_all(items):
    """One proper factor (or None on failure) for each (index, n, attempt)."""
    results = {}
    survivors = []
    for idx, n, attempt in items:
        start = 2 + attempt
        state = [idx, n, attempt + 1, start, start, 1]
        res, surv = _brent_run([state], 1024)
        results.update(res)
        survivors.extend(surv)
    for cap in (2048, 8192, None):
        if not survivors:
            break
        groups = {}
        for st in survivors:
            groups.setdefault(st[2], []).append(st)
        survivors = []
        for group in groups.values():
            group.sort(key=lambda st: -st[1])
            for i in range(0, len(group), 2):
                res, surv = _brent_run(group[i : i + 2], cap)
                results.update(res)
                survivors.extend(surv)
    return results


def _extract_small(n, fac):
    """Divide out prime factors up to 1000; return the remainder."""
    g = gcd(n, PRIMORIAL)
    rem = n
    if g > 1:
        gg = g
        for p in PRIMES:
            if p * p > gg:
                break
            if gg % p == 0:
                gg //= p
                e = 0
                while rem % p == 0:
                    rem //= p
                    e += 1
                fac[p] = e
        if gg > 1:
            e = 0
            while rem % gg == 0:
                rem //= gg
                e += 1
            fac[gg] = e
    return rem


def sigma_all(numbers):
    """sigma(n) for each n in numbers (assumed distinct)."""
    facs = []
    # Work items: [owner, value, exponent multiplier, attempt, known composite]
    pending = []
    for owner, n in enumerate(numbers):
        fac = {}
        facs.append(fac)
        rem = _extract_small(n, fac)
        if rem == 1:
            continue
        if rem < 1000000:
            fac[rem] = fac.get(rem, 0) + 1
        else:
            pending.append([owner, rem, 1, 0, False])
    while pending:
        need_rho = []
        stack = pending
        pending = []
        while stack:
            owner, value, mult, attempt, known = stack.pop()
            if value == 1:
                continue
            if value < 1000000:
                fac = facs[owner]
                fac[value] = fac.get(value, 0) + mult
                continue
            if not known:
                r = isqrt(value)
                if r * r == value:
                    stack.append([owner, r, mult * 2, 0, False])
                    continue
                if is_prime(value):
                    fac = facs[owner]
                    fac[value] = fac.get(value, 0) + mult
                    continue
            need_rho.append([owner, value, mult, attempt])
        if not need_rho:
            break
        items = [(i, item[1], item[3]) for i, item in enumerate(need_rho)]
        results = _pollard_all(items)
        for i, (owner, value, mult, attempt) in enumerate(need_rho):
            factor = results[i]
            if factor is None:
                pending.append([owner, value, mult, attempt + 1, True])
            else:
                pending.append([owner, factor, mult, 0, False])
                pending.append([owner, value // factor, mult, 0, False])
    answers = []
    for fac in facs:
        total = 1
        for p, e in fac.items():
            if e == 1:
                total *= p + 1
            else:
                total *= (pow(p, e + 1) - 1) // (p - 1)
        answers.append(total)
    return answers


def main():
    try:
        names = os.listdir("/input")
    except OSError:
        names = []
    if names:
        name = names[0]
        with open("/input/" + name, "rb") as fh:
            data = fh.read().split()
        count = int(data[0])
        numbers = [int(tok) for tok in data[1 : 1 + count]]
        stem = name[:-3] if name.endswith(".in") else name
        out_path = "/output/" + stem + ".out"
    else:
        import sys

        data = sys.stdin.buffer.read().split()
        if not data:
            return
        count = int(data[0])
        numbers = [int(tok) for tok in data[1 : 1 + count]]
        out_path = None
    unique = list(dict.fromkeys(numbers))
    sigma = dict(zip(unique, sigma_all(unique)))
    text = "\n".join(str(sigma[n]) for n in numbers) + "\n"
    if out_path is not None:
        with open(out_path, "w") as fh:
            fh.write(text)
    else:
        import sys

        sys.stdout.write(text)


if __name__ == "__main__":
    main()
