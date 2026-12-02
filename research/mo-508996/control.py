"""Brute-force two controls. Neither GAP nor tables of marks are used."""
from itertools import permutations, product


def compose(a, b):
    return tuple(a[k] for k in b)


def even(p):
    return sum(x > y for i, x in enumerate(p) for y in p[i+1:]) % 2 == 0


def run(group, identity, multiply, profiles):
    number = {x: i for i, x in enumerate(group)}
    table = [[number[multiply(x, y)] for y in group] for x in group]
    unit = number[identity]
    good = 0
    for triple in product(*profiles):
        ids = tuple(number[x] for x in triple)
        assert all(i != unit and table[i][i] == unit for i in ids)
        reached = {unit}
        queue = [unit]
        for i in queue:
            for g in ids:
                j = table[i][g]
                if j not in reached:
                    reached.add(j)
                    queue.append(j)
        if len(reached) == len(group):
            good += 1
    center = sum(all(table[i][j] == table[j][i] for j in range(len(group))) for i in range(len(group)))
    orbit_size = len(group) // center
    assert good % orbit_size == 0
    return good, good // orbit_size


def main():
    group = [p for p in permutations(range(5)) if even(p)]
    unit = tuple(range(5))
    involutions = [p for p in group if p != unit and compose(p, p) == unit]
    assert len(involutions) == 15
    assert run(group, unit, compose, [involutions] * 3) == (2280, 38)
    print("A5: 2280 generating triples, 38 simultaneous-conjugacy orbits.")
    s3 = list(permutations(range(3)))
    unit = tuple(range(3))
    transpositions = [p for p in s3 if p != unit and compose(p, p) == unit]
    group = list(product(s3, repeat=2))
    profiles = [[(a, unit) for a in transpositions], list(product(transpositions, repeat=2)),
                [(unit, b) for b in transpositions]]
    def multiply(x, y):
        return compose(x[0], y[0]), compose(x[1], y[1])
    assert run(group, (unit, unit), multiply, profiles) == (36, 1)
    print("S3 x S3: 36 generating triples, 1 simultaneous-conjugacy orbit for the indicated profile.")


if __name__ == "__main__":
    main()
