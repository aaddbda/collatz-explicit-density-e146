from collections import defaultdict
def entries(x,D):
    assert x%2==1 and x%3
    Q=3**D
    stack=[(x,0,0,0)]
    groups=defaultdict(list)
    while stack:
        y,j,E,d=stack.pop()
        if 2**(E+36)>=Q*3**j:
            a=next(i for i in range(1,7) if (y<<i)%9==4)
            groups[j,E,a].append(((y<<a)-4)//9)
            continue
        assert j<4*D
        for a in range(1,25):
            w,r=divmod((y<<a)-1,3)
            h=max(0,d+2-a)
            if not r and w%3 and h<=6:
                stack.append((w,j+1,E+a,h))
    key=min(groups,key=lambda k:(-len(groups[k]),k))
    A=sorted(groups[key])
    assert len(set(z%Q for z in A))==len(A) and 27*(A[-1]-A[0])<Q
    return key,A
if __name__=='__main__':
    for D in range(25,34):
        key,A=entries(1,D)
        print(D,key,len(A),A[-1]-A[0],flush=True)
