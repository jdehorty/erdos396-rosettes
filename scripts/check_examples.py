"""Verify the two rows pictured in the README with exact integer arithmetic."""
from math import comb, gcd, prod


def twos(n):
    return (n & -n).bit_length() - 1


def check(n, expected):
    terms = range(n - 2, n + 1)
    for m in terms:
        if comb(2 * m, m) % m:
            raise ValueError(f"{m} is not a governor")
    coefficient = comb(2 * n, n)
    product = prod(terms)
    missing = product // gcd(product, coefficient)
    ledger = tuple(map(twos, terms)), twos(coefficient), missing
    if ledger != expected or twos(coefficient) != n.bit_count():
        raise ValueError(f"Unexpected ledger for {n}: {ledger}")
    print(f"{n - 2}–{n}: needs {twos(product)} twos, supplies {twos(coefficient)}, missing factor {missing}")


if __name__ == "__main__":
    check(2480, ((1, 0, 4), 5, 1))
    check(30592, ((1, 0, 7), 7, 2))
