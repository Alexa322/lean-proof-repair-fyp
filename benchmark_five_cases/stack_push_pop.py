def stack_push_pop(stack: list[int], value: int) -> list[int]:
    pushed: list[int] = [value] + stack
    if len(pushed) == 0:
        return pushed
    else:
        return pushed[1:len(pushed)]
