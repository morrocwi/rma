# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
"""Finite witnesses indexed by the independent statement contract."""

from fractions import Fraction as Q
from itertools import product
from pathlib import Path

import pytest

from rma import (
    FiniteSystem,
    Operator,
    Rect,
    Refusal,
    add,
    admit,
    aggregate,
    basis_certificate,
    change_basis,
    compose,
    decode,
    equivalence,
    fold_word,
    form_certificate,
    identity,
    lift,
    linear_sufficient,
    matmul,
    matrix,
    matvec,
    metric,
    pullback,
    quadratic,
    quadratic_decode,
    query_basis,
    residual,
    rotation_factor,
    run_field,
    scalar_step,
    scale,
    section,
    transpose,
    vector,
    witness_seeds,
)
from rma.core import Matrix, Tape, Vector

eye = identity(2)
Z = scale(0, eye)
X = matrix(((1, 0), (0, 0)))
Y = matrix(((0, 0), (0, 1)))
S = matrix(((1, 1), (0, 1)))
V = matrix(((1, -1), (0, 1)))
QUIET = scalar_step(2, 0)
LOSS = scalar_step(2, Q(1, 2))
MIX = scalar_step(1, Q(1, 4))
P = Operator(S, (X, Y))
R = Operator(V, (Y,))
SEEDS = witness_seeds(2)


def test_c1_1() -> None:
    for z in SEEDS:
        assert compose(P, R).run(z, (Q(7),)) == R.run(*P.run(z, (Q(7),)))
    with pytest.raises(ValueError):
        compose(P, Operator(identity(1)))


def test_c1_2() -> None:
    assert compose(compose(P, R), MIX) == compose(P, compose(R, MIX))


def test_c1_3() -> None:
    unit = Operator(eye)
    assert compose(unit, P) == compose(P, unit) == P


def test_c1_4() -> None:
    p, q = Operator(S, (Z,)), Operator(V)
    assert compose(p, q).a == eye
    assert len(compose(p, q).forms) == len(compose(q, p).forms) == 1
    assert compose(p, q) != Operator(eye) != compose(q, p)
    assert compose(Operator(S), q) == Operator(eye)


def test_c1_5() -> None:
    word = (QUIET, LOSS, MIX)
    u, forms = eye, []
    for p in word:
        forms.append(pullback(u, p.forms[0]))
        u = matmul(p.a, u)
    assert fold_word(2, word) == Operator(u, tuple(forms))
    assert fold_word(2, ()) == Operator(eye)


def test_c1_6() -> None:
    assert pullback(S, X) == transpose(pullback(S, X))
    assert pullback(eye, S) != transpose(pullback(eye, S))


def test_c2_1() -> None:
    assert equivalence(P, P) == (True, True, True)
    assert equivalence(P, Operator(S, (Y, X))) == (True, True, False)


def test_c2_2() -> None:
    assert aggregate(compose(P, R)) == add(aggregate(P), pullback(S, aggregate(R)))


def test_c2_3() -> None:
    pairs = ((P, Operator(S, (Y, X))), (R, Operator(V, (Z,))), (P, P))
    for a, b in pairs:
        for c, d in pairs:
            before = zip(equivalence(a, b), equivalence(c, d), strict=True)
            after = equivalence(compose(a, c), compose(b, d))
            assert all(not (x and y) or z for (x, y), z in zip(before, after, strict=True))


def test_c2_4() -> None:
    candidates = (X, Y, eye, Z, matrix(((0, 1), (1, 0))))
    for h, k in product(candidates, repeat=2):
        assert (tuple(quadratic(h,z) for z in SEEDS) ==
                tuple(quadratic(k,z) for z in SEEDS)) == (h == k)
    skew = matrix(((0, 1), (-1, 0)))
    assert all(quadratic(skew,z) == 0 for z in SEEDS) and skew != Z
    assert quadratic(X, SEEDS[1]) == quadratic(Z, SEEDS[1]) and X != Z


def test_c2_5() -> None:
    candidates = (P, R, Operator(S, (Y, X)), Operator(S, (X,)), P)
    for p, q in product(candidates, repeat=2):
        assert all(p.run(z) == q.run(z) for z in SEEDS) == (p == q)


def test_c2_6() -> None:
    assert equivalence(Operator(eye,(X,Y)), Operator(eye,(Y,X))) == (True,True,False)
    assert equivalence(Operator(eye,(Z,)), Operator(eye,(eye,))) == (True,False,False)


def test_c3_1() -> None:
    for z in SEEDS:
        u, t = change_basis(P,S,V).run(z)
        assert P.run(matvec(S,z)) == (matvec(S,u),t)
    with pytest.raises(ValueError):
        change_basis(P,S,S)


def test_c3_2() -> None:
    assert change_basis(compose(P,R),S,V) == compose(change_basis(P,S,V),change_basis(R,S,V))


def test_c3_3() -> None:
    assert change_basis(change_basis(P,S,V),V,S) == P


def test_c4_1() -> None:
    for word in ((), (QUIET,LOSS,QUIET)):
        p = fold_word(2,word)
        assert aggregate(p) == add(eye,scale(-1,pullback(p.a,eye)))
    bad = Operator(eye,(X,))
    assert aggregate(bad) != add(eye,scale(-1,pullback(bad.a,eye)))


def collision() -> tuple[Operator, Operator]:
    return (fold_word(2,(LOSS,QUIET,QUIET,QUIET)),
            fold_word(2,(QUIET,QUIET,LOSS,QUIET)))


def test_c4_2() -> None:
    p,q = collision()
    assert p.a == q.a and aggregate(p) == aggregate(q)
    assert aggregate(Operator(eye,(X,))) != aggregate(Operator(eye,(Y,)))


def variable_ledger() -> tuple[Operator, Matrix, Matrix, Matrix]:
    a,b = MIX,LOSS
    g,h = metric(1),metric(2)
    return compose(a,b),g,h,pullback(a.a,add(h,scale(-1,g)))


def test_c4_3() -> None:
    p,g,h,w = variable_ledger()
    boundary = add(g,scale(-1,pullback(p.a,h)))
    assert aggregate(p) == add(boundary,w)
    assert w != Z and aggregate(p) != boundary
    # One-step boundary, and no empty-word variable-metric extension.
    assert aggregate(MIX) == add(g, scale(-1, pullback(MIX.a, g)))
    assert Z != add(g, scale(-1, h))


def test_c4_4() -> None:
    p,g,h,w = variable_ledger()
    for z in SEEDS:
        u,t = p.run(z)
        assert quadratic(h,u)+sum(t) == quadratic(g,z)+quadratic(w,z)


def projection() -> tuple[Rect, Rect, Rect]:
    p = Rect((vector((1,0)),),2)
    d = section(p)
    return p,d,residual(p,d)


def test_c5_1() -> None:
    p,d,n = projection()
    assert p.mul(n) == Rect((vector((0,0)),),2)
    w = vector((0,2))
    assert n.mv(w) == w
    for z in SEEDS:
        assert tuple(a+b for a,b in zip(d.mv(p.mv(z)),n.mv(z),strict=True)) == z
    with pytest.raises(ValueError):
        residual(p, Rect((vector((0,)),vector((0,))),1))


def test_c5_2() -> None:
    p,d,_ = projection()
    for z in SEEDS:
        assert quadratic_decode(p,d,X,p.mv(z)) == quadratic(X,z)
    with pytest.raises(ValueError):
        quadratic_decode(p,d,Y,vector((1,)))


def pairs(n: Rect) -> tuple[tuple[Vector,Vector], ...]:
    cols = tuple(zip(*n.rows,strict=True))
    zero = vector((0,0))
    return tuple((z,tuple(a+b for a,b in zip(z,w,strict=True)))
                 for z in (zero,*eye) for w in cols)


def test_c5_3() -> None:
    p,_,n = projection()
    for h in (X,Y,Z,eye):
        assert all(quadratic(h,a)==quadratic(h,b) for a,b in pairs(n)) == (
            Rect(h,2).mul(n)==Rect(Z,2))
    assert all(p.mv(a)==p.mv(b) for a,b in pairs(n))
    off = matrix(((0,1),(1,0)))
    w = vector((0,1))
    assert quadratic(off,w)==0 and Rect(off,2).mul(n)!=Rect(Z,2)


def test_c5_4() -> None:
    p,_,n = projection()
    for h in (Y,eye,matrix(((0,1),(1,0)))):
        assert any(p.mv(a)==p.mv(b) and quadratic(h,a)!=quadratic(h,b) for a,b in pairs(n))


def test_c5_5() -> None:
    p,d,_ = projection()
    hs = (X,Z,scale(2,X))
    for z in SEEDS:
        assert tuple(quadratic_decode(p,d,h,p.mv(z)) for h in hs)==tuple(quadratic(h,z) for h in hs)


def test_c5_6() -> None:
    p,d,n = projection()
    m = Rect((vector((1,0)),),2)
    for z in SEEDS:
        assert m.mv(z)==m.mul(d).mv(p.mv(z))
    w = vector((0,1))
    assert p.mv(w)==vector((0,)) and Rect(eye,2).mv(w)!=vector((0,0))
    assert Rect(eye,2).mul(n)!=Rect(Z,2)
    assert Rect(X,2).mul(n)==Rect(Z,2) and n!=Rect(Z,2)
    full=Rect(eye,2)
    assert residual(full,section(full))==Rect(Z,2)


def test_c5_7() -> None:
    p,d,n=projection()
    for h in (X,Y,Z,eye):
        r=Rect(h,2)
        assert (r.mul(n)==Rect(Z,2))==(r==r.mul(d).mul(p))


def test_c6_1() -> None:
    hs=(X,Y,matrix(((1,2),(2,3))))
    c=form_certificate(hs,2)
    for z in SEEDS:
        assert c.w.mv(lift(z))==tuple(quadratic(h,z) for h in hs)


def test_c6_2() -> None:
    c=form_certificate((X,Y,add(X,Y)),2)
    for z in SEEDS:
        assert c.decoder.mv(c.b.mv(lift(z)))==c.w.mv(lift(z))
    assert not type(c)(c.w,c.b,Rect(((Q(0),Q(0)),)*3,2),c.r,c.j).valid()


def test_c6_3() -> None:
    rows=tuple(vector(row) for row in product(range(-1,2),repeat=3))
    for a,b in product(rows,repeat=2):
        x,y=Rect((a,),3),Rect((b,),3)
        assert all(x.mv(lift(z))==y.mv(lift(z)) for z in SEEDS)==(x==y)


def test_c6_4() -> None:
    c=form_certificate((X,Y,add(X,Y)),2)
    assert c.valid() and len(c.b.rows)==2
    e=Rect(identity(3),3)
    assert c.w.mul(e)==c.w and len(c.b.rows)<=len(e.rows)
    # Without B=R*W, a zero W has a spurious two-row B.
    w=Rect((vector((0,0)),),2)
    b=Rect(eye,2)
    decoder=Rect((vector((0,0)),),2)
    assert decoder.mul(b)==w and b.mul(b)==b
    assert Rect(((),),0).mul(Rect((),2))==w
    assert not type(c)(w,b,decoder,Rect((vector((0,)),)*2,1),b).valid()


def test_c6_5() -> None:
    c=form_certificate((X,Y,add(X,Y)),2)
    e=Rect(identity(3),3)
    for z in SEEDS:
        assert c.w.mv(lift(z))==c.w.mul(e).mv(lift(z))
    assert len(c.b.rows)<=len(e.rows)


def test_c6_6() -> None:
    for w in (Rect((),3),Rect(((),()),0),Rect(Z,2),Rect(eye,2),
              Rect((vector((1,2)),vector((2,4))),2)):
        c=basis_certificate(w)
        assert c.valid()
        d=section(w)
        assert w.mul(d).mul(w)==w
    with pytest.raises(ValueError):
        Rect((),-1)
    with pytest.raises(ValueError):
        Rect((vector((1,)),),2)
    with pytest.raises(ValueError):
        Rect(eye,2).mul(Rect((),2))
    with pytest.raises(ValueError):
        Rect(eye,2).mv(vector((1,)))
    c=basis_certificate(Rect(eye,2))
    assert not type(c)(c.w,c.b,Rect((),1),c.r,c.j).valid()


def test_c7_1() -> None:
    for q in (Q(-5, 2), Q(-1), Q(0), Q(1, 3), Q(1), Q(7, 2)):
        a = matrix(((0, -q), (1, 0)))
        a2 = matmul(a, a)
        assert a2 == scale(-q, eye)
        assert matmul(a2, a2) == scale(q*q, eye)
    for lam in (Q(0),Q(1,4),Q(1,2)):
        a=scalar_step(2,lam).a
        q=rotation_factor(lam)
        b=matmul(a,a)
        assert b==scale(-q,eye) and matmul(b,b)==scale(q*q,eye)
    assert matmul(transpose(QUIET.a),QUIET.a)==eye
    assert matmul(LOSS.a,LOSS.a)==scale(Q(-1,3),eye)
    assert matmul(MIX.a,MIX.a)!=scale(-rotation_factor(Q(1,4)),eye)


def test_c7_2() -> None:
    u=eye
    for i,p in enumerate((LOSS,QUIET,LOSS,QUIET),1):
        u=matmul(p.a,u)
        assert all((u[r][c]!=0)==((r+c)%2==i%2) for r,c in product(range(2),repeat=2))


def test_c7_3() -> None:
    p=fold_word(2,(LOSS,QUIET,LOSS,QUIET))
    assert all(h[0][1]==h[1][0]==0 for h in p.forms)
    assert MIX.forms[0][0][1]!=0


def test_c7_4() -> None:
    p=fold_word(2,(LOSS,LOSS,QUIET))
    decoder=Rect(tuple((h[0][0],h[1][1]) for h in p.forms),2)
    for x,y in SEEDS:
        assert decoder.mv((x*x,y*y))==p.run((x,y))[1]


def test_c7_5() -> None:
    for ls in product((Q(0),Q(1,4),Q(1,2)),repeat=4):
        p=fold_word(2,tuple(scalar_step(2,lam) for lam in ls))
        rank=len(form_certificate(p.forms,2).b.rows)
        assert rank==int(any(ls[::2]))+int(any(ls[1::2]))


def test_c7_6() -> None:
    p=fold_word(2,(scalar_step(2,Q(1,4)),LOSS,scalar_step(1,Q(1,2))))
    w=form_certificate(p.forms,2).w
    assert w.rows==matrix(((0,0,Q(16,25)),(Q(8,9),0,0),
                           (Q(2,81),Q(-8,45),Q(8,25))))
    assert w.rows[0][2]*w.rows[1][0]*w.rows[2][1]==Q(-1024,10125)
    assert len(basis_certificate(w).b.rows)==3
    inv = matrix(((0, Q(9, 8), 0),
                  (Q(45, 16), Q(5, 32), Q(-45, 8)),
                  (Q(25, 16), 0, 0)))
    assert matmul(w.rows, inv) == matmul(inv, w.rows) == identity(3)


def test_c9_1() -> None:
    for k,lam in product((Q(1),Q(2)),(Q(0),Q(1,2))):
        for x,y in SEEDS:
            u,v=matvec(scalar_step(k,lam).a,(x,y))
            assert v==x and (1+lam)*(u-x)==(1-lam)*(x-y)-k*x


def test_c9_2() -> None:
    for x,y in SEEDS:
        u=matvec(LOSS.a,(x,y))[0]
        assert all(((Q(3,2)*(v-x)==Q(1,2)*(x-y)-2*x)==(v==u)) for v in (u,u+1,u-1))
    # lambda=-1, k=2, x=y=0: every successor solves the update.
    assert all(0*(v-0)==2*(0-0)-2*0 for v in (0,1))


def test_c9_3() -> None:
    for x,y in SEEDS:
        out,t=LOSS.run((x,y))
        assert t==(Q(1,2)*(out[0]-y)**2,) and t[0]>=0
    assert Q(-1,2)*(Q(2)-Q(0))**2<0


def test_c9_4() -> None:
    for z in SEEDS:
        u,t=MIX.run(z)
        assert quadratic(metric(1),z)==quadratic(metric(1),u)+t[0]


def test_c9_5() -> None:
    g=metric(1)
    assert MIX.forms[0]==add(g,scale(-1,pullback(MIX.a,g)))


def test_c9_6() -> None:
    for k in (Q(1,2),Q(1),Q(2),Q(5,2)):
        for x,y in SEEDS:
            assert quadratic(metric(k),(x,y))==k/4*(x+y)**2+(4-k)/4*(x-y)**2>0
    assert quadratic(matrix(((1,-1),(-1,1))),vector((1,1)))==0
    assert quadratic(metric(2),vector((0,0)))==0


def test_c9_7() -> None:
    a,b=MIX.a[0]
    v=matrix(((0,1),(1/b,-a/b)))
    assert matmul(MIX.a,v)==matmul(v,MIX.a)==eye
    singular=matrix(((0,0),(1,0)))
    assert matvec(singular,vector((0,1)))==vector((0,0))


def selector(z: Vector,t: Tape,c: int) -> Operator:
    return LOSS if t and t[-1]>c else QUIET


def test_c10_1() -> None:
    z=vector((1,1))
    t=vector((2,))
    u,v,w=run_field(selector,(0,0,0),z,t)
    assert fold_word(2,w).run(z,t)==(u,v)


def test_c10_2() -> None:
    z=vector((1,1))
    t=vector((2,))
    for i in range(4):
        assert run_field(selector,(0,)*i,z,t)[1][:len(t)]==t


def test_c10_3() -> None:
    z=vector((1,1))
    t=vector((2,))
    a,b,w=run_field(selector,(0,1),z,t)
    c,d,v=run_field(selector,(0,2),a,b)
    assert run_field(selector,(0,1,0,2),z,t)==(c,d,w+v)


def test_c10_4() -> None:
    z=vector((1,1))
    assert run_field(selector,(0,),z)[0]==vector((-1,1))
    assert run_field(selector,(0,),z,vector((1,)))[0]==vector((Q(-1,3),1))


def test_c11_1() -> None:
    p,q=collision()
    assert p.a==q.a==matrix(((1,0),(0,Q(1,3))))
    assert aggregate(p)==aggregate(q)==scale(Q(8,9),Y)


def test_c11_2() -> None:
    p,q=collision()
    z=vector((1,1))
    assert p.run(z)[1]==vector((Q(8,9),0,0,0))
    assert q.run(z)[1]==vector((0,0,Q(8,9),0))
    assert equivalence(p,q)==(True,True,False)


def test_c11_3() -> None:
    p,q=collision()
    z=vector((1,1))
    def encode(op: Operator) -> tuple[Matrix, Matrix]:
        return op.a,aggregate(op)
    lookup={encode(p):p.run(z)[1]}
    assert encode(p)==encode(q) and lookup[encode(q)]!=q.run(z)[1]


def system() -> FiniteSystem:
    return FiniteSystem(((2,0),(3,1),(0,2),(1,3)),
                        ((0,),(0,),(1,),(1,)),
                        (((1,0),(0,)),((1,0),(0,)),
                         ((2,),(0,)),((2,),(0,))))


LABELS=(0,0,1,1)
REPS=(0,2)


def test_c12_1() -> None:
    s=system()
    q=admit(s,LABELS,REPS)
    assert isinstance(q,FiniteSystem)
    for i,j in product(range(4),range(2)):
        assert LABELS[s.f[i][j]]==q.f[LABELS[i]][j]
        assert s.obs[i]==q.obs[LABELS[i]]


def test_c12_2() -> None:
    s=system()
    q=admit(s,LABELS,REPS)
    assert isinstance(q,FiniteSystem)
    for i in range(4):
        a,b,_=s.run(i,(0,1,0,0))
        c,d,_=q.run(LABELS[i],(0,1,0,0))
        assert tuple(LABELS[x] for x in a)==c and b==d


def test_c12_3() -> None:
    s=system()
    bad=FiniteSystem((s.f[0],(1,1),*s.f[2:]),s.obs,s.appends)
    assert admit(bad,LABELS,REPS)==Refusal("transition",1,0,0)
    bad=FiniteSystem(s.f,((0,),(9,),*s.obs[2:]),s.appends)
    assert admit(bad,LABELS,REPS)==Refusal("observation",1,0,0)
    with pytest.raises(ValueError):
        admit(s,LABELS,(1,1))
    with pytest.raises(ValueError):
        admit(s,(0,),REPS)


def test_c13_1() -> None:
    s=system()
    q=admit(s,LABELS,REPS)
    assert isinstance(q,FiniteSystem)
    for i in range(4):
        assert s.appends[i]==q.appends[LABELS[i]]


def test_c13_2() -> None:
    s=system()
    q=admit(s,LABELS,REPS)
    assert isinstance(q,FiniteSystem)
    for i in range(4):
        a,b,t=s.run(i,(0,1,0),vector((7,)))
        c,d,u=q.run(LABELS[i],(0,1,0),vector((7,)))
        assert tuple(LABELS[x] for x in a)==c and b==d and t==u


def test_c13_3() -> None:
    s=system()
    bad=FiniteSystem(s.f,s.obs,(s.appends[0],((0,1),(0,)),*s.appends[2:]))
    assert admit(bad,LABELS,REPS)==Refusal("append",1,0,0)
    q=admit(bad,LABELS,REPS,ordered=False)
    assert isinstance(q,FiniteSystem)
    assert bad.run(0,(0,))[2]!=bad.run(1,(0,))[2]
    assert q.run(0,(0,))[2]==((),())


def test_certificate_faults(monkeypatch: pytest.MonkeyPatch) -> None:
    import rma.certificates as module

    real = module._coordinates
    calls = 0

    def fail_at(rows: tuple[Vector, ...], target: Vector) -> Vector | None:
        nonlocal calls
        calls += 1
        return None if calls == stop else real(rows, target)

    for stop, message in ((2, "span"), (3, "right inverse")):
        calls = 0
        monkeypatch.setattr(module, "_coordinates", fail_at)
        with pytest.raises(ArithmeticError, match=message):
            basis_certificate(Rect((vector((1,)),),1))
    monkeypatch.setattr(module, "_coordinates", real)
    cert = basis_certificate(Rect(eye,2))
    monkeypatch.setattr(module.BasisCertificate, "valid", lambda self: False)
    with pytest.raises(ArithmeticError, match="invalid basis"):
        basis_certificate(Rect(eye,2))
    bad = module.BasisCertificate(cert.w, cert.b, cert.decoder,
                                  Rect(Z,2), cert.j)
    monkeypatch.setattr(module, "basis_certificate", lambda w: bad)
    with pytest.raises(ArithmeticError, match="section certificate"):
        section(Rect(eye,2))


def test_quotient_validation() -> None:
    for args in (((),(),()), (((2,),),((),),(((),),)),
                 (((0,),),(),(((),),)), (((0,),),((),),())):
        with pytest.raises(ValueError):
            FiniteSystem(*args)
    s = system()
    with pytest.raises(ValueError):
        s.run(-1,())
    with pytest.raises(ValueError):
        s.run(0,(2,))


@pytest.fixture(scope="module")
def frozen_counts() -> dict[str,int]:
    from rma.check import run_checks

    return run_checks()


def test_c8_1(frozen_counts: dict[str,int]) -> None:
    assert frozen_counts["scalar"] == 300


def test_c8_2(frozen_counts: dict[str,int]) -> None:
    assert frozen_counts["composition"] == 1296


def test_c8_3(frozen_counts: dict[str,int]) -> None:
    assert frozen_counts["associativity"] == 64


def test_c8_4(frozen_counts: dict[str,int]) -> None:
    assert frozen_counts["covariance"] == 108


def test_c8_5(frozen_counts: dict[str,int]) -> None:
    assert frozen_counts["ledger"] == 4


def test_c8_6(frozen_counts: dict[str,int]) -> None:
    assert frozen_counts["rotation"] == 3


def test_c8_7(frozen_counts: dict[str,int]) -> None:
    assert frozen_counts["controls"] == 32
    # Compare against the corrected contract's literal expected outputs.
    path = Path(__file__).resolve().parents[1] / "docs/STATEMENTS_v0.3.1.md"
    table = path.read_text(encoding="utf-8").split("### RMA-C8.7", 1)[1]
    table = table.split("### RMA-C8.8", 1)[0]
    rows = [line for line in table.splitlines() if line.startswith("| (")]
    assert len(rows) == 9
    a, b = collision()
    steps = tuple(scalar_step(k, lam) for k in (Q(1,2), Q(1), Q(2), Q(5,2))
                  for lam in (Q(0), Q(1,4), Q(1,2)))
    words = (a, b, fold_word(2, steps))
    assert equivalence(a, b) == (True, True, False)
    for row, seed in zip(rows, product(range(-1, 2), repeat=2), strict=True):
        cells = [cell.strip() for cell in row.strip("|").split("|")]
        z = vector(seed)
        assert tuple(map(Q, cells[0].strip("()").split(","))) == z
        for op, cell in zip(words, cells[1:], strict=True):
            expected = tuple(map(Q, cell.strip("()").split(",")))
            basis, coeff = query_basis(op.forms, 2)
            values = tuple(quadratic(h, z) for h in basis)
            assert decode(coeff, values) == op.run(z)[1] == expected
    assert linear_sufficient(((1, 0),), (X,), 2)
    assert not linear_sufficient(((0, 1),), (X,), 2)
    for tape, end, records, word in (
        ((), vector((1,-1)), vector((0,0,0)), (QUIET,)*3),
        (vector((2,)), vector((Q(1,9),Q(-1,3))),
         vector((2,Q(8,9),Q(8,9),Q(8,81))), (LOSS,)*3),
    ):
        assert run_field(selector, (0,0,0), vector((1,1)), tape) == (end, records, word)


def test_c8_8(frozen_counts: dict[str,int]) -> None:
    assert sum(frozen_counts.values()) == 1807


def test_hypothesis_controls() -> None:
    # C2.5/C6.3: omit mixed seeds and distinct forms can coincide.
    off = matrix(((0, 1), (1, 0)))
    assert all(quadratic(off, z) == 0 for z in eye)
    assert quadratic(off, vector((1, 1))) == 2
    # C5.1: dropping PDP=P invalidates PN=0.
    p, _, _ = projection()
    bad_d = Rect((vector((0,)), vector((0,))), 1)
    assert p.mul(bad_d).mul(p) != p and p.mul(Rect(eye, 2)) != Rect((vector((0,0)),),2)
    # C5.2: same projected value, differing required query.
    assert p.mv(vector((0,0))) == p.mv(vector((0,1)))
    assert quadratic(Y, vector((0,0))) != quadratic(Y, vector((0,1)))
    # C6.4: without BJ=I, a dependent basis exaggerates rank.
    w = Rect((vector((1,0)),),2)
    b = Rect((vector((1,0)),)*2,2)
    decoder = Rect((vector((1,0)),),2)
    r = Rect((vector((1,)),)*2,1)
    assert decoder.mul(b)==w and r.mul(w)==b
    assert len(b.rows)>len(w.rows)
    # C7.2: at lambda=1, q=0 and the nonzero prefix fails.
    a = matrix(((0,0),(1,0)))
    assert matmul(a,a)==Z
    # C10.3: resetting Tape between runs changes the selector.
    z=vector((1,1))
    end,t,_=run_field(selector,(0,),z,vector((1,)))
    assert run_field(selector,(0,),end,t)[0]!=run_field(selector,(0,),end)[0]
