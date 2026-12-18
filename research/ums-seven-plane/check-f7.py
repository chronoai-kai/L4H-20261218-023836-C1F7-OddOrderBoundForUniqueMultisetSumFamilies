from itertools import combinations, product

def compositions(total, length):
    if length == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for tail in compositions(total - first, length - 1):
            yield (first,) + tail

def certificate(n, points):
    target = tuple(sum(point[j] for point in points) % 7 for j in range(2))
    for k in compositions(n, n):
        if k == (1,) * n:
            continue
        if all(sum(k_i * point[j] for k_i, point in zip(k, points)) % 7 == target[j] for j in range(2)):
            return k
    return None

for n in (5, 6):
    fixed = ((0, 0), (1, 0), (0, 1))
    remainder = sorted(set(product(range(7), repeat=2)) - set(fixed))
    candidates = 0
    survivors = 0
    first_survivor = None
    certificates = set()
    for tail in combinations(remainder, n - len(fixed)):
        candidates += 1
        points = fixed + tail
        cert = certificate(n, points)
        if cert is None:
            survivors += 1
            if first_survivor is None:
                first_survivor = points
        else:
            certificates.add(cert)
    print(f'n={n} candidates={candidates} UMS={survivors} certificates_used={len(certificates)} first_UMS={first_survivor}')
