def binary_search(xs: list[int], target: int) -> int:
    if len(xs) == 0:
        return -1
    else:
        mid = len(xs) // 2
        if xs[mid] == target:
            return mid
        else:
            if xs[mid] < target:
                right = binary_search(xs[mid + 1:len(xs)], target)
                if right == -1:
                    return -1
                else:
                    return mid + 1 + right
            else:
                return binary_search(xs[0:mid], target)
