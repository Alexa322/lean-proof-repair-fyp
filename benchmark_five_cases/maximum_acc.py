def maximum_acc(xs: list[int], current: int) -> int:
    if len(xs) == 0:
        return current
    else:
        if xs[0] > current:
            return maximum_acc(xs[1:len(xs)], xs[0])
        else:
            return maximum_acc(xs[1:len(xs)], current)
