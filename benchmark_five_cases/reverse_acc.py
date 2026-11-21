def reverse_acc(xs: list[int], acc: list[int]) -> list[int]:
    if len(xs) == 0:
        return acc
    else:
        return reverse_acc(xs[1:len(xs)], [xs[0]] + acc)
