import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

private structure LatticeRows6415 (o g a h m k P Q C loss R d c i y j n u b : ℤ) : Prop where
  ho : -i≤o
  hg : 0≤g
  ha : 0≤a
  hh : -i≤h
  he : a+h = 2*o+y
  hm : 0≤m
  hM : m+4*c≤2*(o+2*g)
  hk : 2*n-2*i+4*c≤k
  hl : loss≤2*m-(o+2*g)+2*i
  hp : 0≤P
  hpy : o+y-1≤2*P
  hp1 : j≤P
  hq1 : j≤Q
  hcP : P+j-1≤2*C
  hcQ : Q+j-1≤2*C
  hr : o+2*g-m-i-a = 2*R
  hd : o+2*g+1≤m
  oj : o = 2*j+u
  mn : m = 2*n-b
  cs0 : ((d = 0) ∧ (i = 0)) ∨ ((d = 1) ∧ (i = 0)) ∨ ((d = 1) ∧ (i = 1))
  cs1 : ((c = 0)) ∨ ((c = 1) ∧ (i = 0) ∧ (a = 1) ∧ (2≤h) ∧ (1≤o))
  cs2 : ((u = 0)) ∨ ((u = 1))
  cs3 : ((b = 0)) ∨ ((b = 1))
  cs4 : ((y = 0)) ∨ ((y = 1))
  cs5 : ((g = 0)) ∨ ((1≤g))
  cs6 : ((g-i-R≤P)) ∨ ((2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P))
  cs7 : ((o+g-a-R≤Q)) ∨ ((2*(o+g-a-R)-(o+2*g-n-a)-1≤2*Q))
  parA : ((u=0 ∧ d=1) ∨ (u=1 ∧ d=0)) → 1≤a+d-i-m
  parB : ((u=0 ∧ y=1) ∨ (u=1 ∧ y=0)) → 2*(d-i)+1≤h+2*d-i-m
  source : d=1 → (g=0 → y=0) ∧ (1≤g → y=1)


private theorem latticeLeaf0 {o g a m k P Q C loss R c i j n u b : ℤ} (P0 : g-i-R≤P) (Q0 : o+g-a-R≤Q) (b0 : b = 0) (c0 : c = 0) (contra1 : k+3*C+7*i-4*c+1≤loss) (g0 : g = 0) (hM : m+4*c≤2*(o+2*g)) (hcP : P+j-1≤2*C) (hcQ : Q+j-1≤2*C) (hd : o+2*g+1≤m) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) : False := by
  linarith only [P0, Q0, b0, c0, contra1, g0, hM, hcP, hcQ, hd, hk, hl, hr, i0, mn, oj, u0]

private theorem latticeLeaf1 {o g a m k Q C loss R c i j n u b : ℤ} (Q1 : 2*(o+g-a-R)-(o+2*g-n-a)-1≤2*Q) (b0 : b = 0) (c0 : c = 0) (contra1 : k+3*C+7*i-4*c+1≤loss) (g0 : g = 0) (hM : m+4*c≤2*(o+2*g)) (hcQ : Q+j-1≤2*C) (hd : o+2*g+1≤m) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) : False := by
  linarith only [Q1, b0, c0, contra1, g0, hM, hcQ, hd, hk, hl, hr, i0, mn, oj, u0]

private theorem latticeLeaf2 {o g a h m k P C loss R c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (b0 : b = 0) (c0 : c = 0) (contra1 : k+3*C+7*i-4*c+1≤loss) (g0 : g = 0) (hM : m+4*c≤2*(o+2*g)) (hcP : P+j-1≤2*C) (hd : o+2*g+1≤m) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) (y0 : y = 0) : False := by
  linarith only [P1, b0, c0, contra1, g0, hM, hcP, hd, he, hk, hl, hr, i0, mn, oj, u0, y0]

private theorem latticeLeaf3 {o g a m k P C loss R c i j n u b : ℤ} (P0 : g-i-R≤P) (b0 : b = 0) (c0 : c = 0) (contra1 : k+3*C+7*i-4*c+1≤loss) (g1 : 1≤g) (hM : m+4*c≤2*(o+2*g)) (ha : 0≤a) (hcP : P+j-1≤2*C) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (ho : -i≤o) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) : False := by
  linarith only [P0, b0, c0, contra1, g1, hM, ha, hcP, hk, hl, ho, hr, i0, mn, oj, u0]

private theorem latticeLeaf4 {o g a h m k Q C loss R c i y j n u b : ℤ} (Q0 : o+g-a-R≤Q) (b0 : b = 0) (c0 : c = 0) (contra1 : k+3*C+7*i-4*c+1≤loss) (g1 : 1≤g) (hM : m+4*c≤2*(o+2*g)) (hcQ : Q+j-1≤2*C) (he : a+h = 2*o+y) (hh : -i≤h) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (ho : -i≤o) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) (y0 : y = 0) : False := by
  linarith only [Q0, b0, c0, contra1, g1, hM, hcQ, he, hh, hk, hl, ho, hr, i0, mn, oj, u0, y0]

private theorem latticeLeaf5 {o g a m k Q C loss R c i j n u b : ℤ} (Q1 : 2*(o+g-a-R)-(o+2*g-n-a)-1≤2*Q) (b0 : b = 0) (c0 : c = 0) (contra1 : k+3*C+7*i-4*c+1≤loss) (hM : m+4*c≤2*(o+2*g)) (hcQ : Q+j-1≤2*C) (hd : o+2*g+1≤m) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (ho : -i≤o) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) : False := by
  first | omega | grind

private theorem latticeLeaf6 {o g a h m k P C loss R d c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (b0 : b = 0) (contra1 : k+3*C+7*i-4*c+1≤loss) (ha : 0≤a) (hcP : P+j-1≤2*C) (hd : o+2*g+1≤m) (he : a+h = 2*o+y) (hg : 0≤g) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (pb : 2*(d-i)+1≤h+2*d-i-m) (u0 : u = 0) (y1 : y = 1) : False := by
  linarith only [P1, b0, contra1, ha, hcP, hd, he, hg, hk, hl, hr, i0, mn, oj, pb, u0, y1]

private theorem latticeLeaf7 {o g a h m k P C loss d c i y j n u b : ℤ} (b0 : b = 0) (contra1 : k+3*C+7*i-4*c+1≤loss) (g1 : 1≤g) (ha : 0≤a) (hcP : P+j-1≤2*C) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hp : 0≤P) (hpy : o+y-1≤2*P) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (pb : 2*(d-i)+1≤h+2*d-i-m) (u0 : u = 0) (y1 : y = 1) : False := by
  linarith only [b0, contra1, g1, ha, hcP, he, hk, hl, hp, hpy, i0, mn, oj, pb, u0, y1]

private theorem latticeLeaf8 {o g m k P C loss c i y j n u b : ℤ} (b1 : b = 1) (c0 : c = 0) (contra1 : k+3*C+7*i-4*c+1≤loss) (g0 : g = 0) (hM : m+4*c≤2*(o+2*g)) (hcP : P+j-1≤2*C) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hp : 0≤P) (hpy : o+y-1≤2*P) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) (y0 : y = 0) : False := by
  linarith only [b1, c0, contra1, g0, hM, hcP, hk, hl, hp, hpy, i0, mn, oj, u0, y0]

private theorem latticeLeaf9 {o g a m k P C loss R c i j n u b : ℤ} (P0 : g-i-R≤P) (b1 : b = 1) (c0 : c = 0) (contra1 : k+3*C+7*i-4*c+1≤loss) (g1 : 1≤g) (hM : m+4*c≤2*(o+2*g)) (ha : 0≤a) (hcP : P+j-1≤2*C) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (ho : -i≤o) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) : False := by
  linarith only [P0, b1, c0, contra1, g1, hM, ha, hcP, hk, hl, ho, hr, i0, mn, oj, u0]

private theorem latticeLeaf10 {o g a h m k P C loss R c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (b1 : b = 1) (contra1 : k+3*C+7*i-4*c+1≤loss) (g1 : 1≤g) (hcP : P+j-1≤2*C) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hm : 0≤m) (ho : -i≤o) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) (y0 : y = 0) : False := by
  linarith only [P1, b1, contra1, g1, hcP, he, hk, hl, hm, ho, hr, i0, mn, oj, u0, y0]

private theorem latticeLeaf11 {o g a h m k P C loss d c i y j n u b : ℤ} (b1 : b = 1) (c0 : c = 0) (contra1 : k+3*C+7*i-4*c+1≤loss) (hM : m+4*c≤2*(o+2*g)) (ha : 0≤a) (hcP : P+j-1≤2*C) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hp : 0≤P) (hpy : o+y-1≤2*P) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (pb : 2*(d-i)+1≤h+2*d-i-m) (u0 : u = 0) (y1 : y = 1) : False := by
  linarith only [b1, c0, contra1, hM, ha, hcP, he, hk, hl, hp, hpy, i0, mn, oj, pb, u0, y1]

private theorem latticeLeaf12 {o g a h m d i y : ℤ} (d0 : d = 0) (hd : o+2*g+1≤m) (he : a+h = 2*o+y) (hg : 0≤g) (pa : 1≤a+d-i-m) (pb : 2*(d-i)+1≤h+2*d-i-m) (y0 : y = 0) : False := by
  linarith only [d0, hd, he, hg, pa, pb, y0]

private theorem latticeLeaf13 {o g a m k P C loss R d c i j n u b : ℤ} (P0 : g-i-R≤P) (b0 : b = 0) (c0 : c = 0) (contra1 : k+3*C+7*i-4*c+1≤loss) (d0 : d = 0) (hM : m+4*c≤2*(o+2*g)) (hcP : P+j-1≤2*C) (hd : o+2*g+1≤m) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (pa : 1≤a+d-i-m) (u1 : u = 1) : False := by
  linarith only [P0, b0, c0, contra1, d0, hM, hcP, hd, hk, hl, hr, i0, mn, oj, pa, u1]

private theorem latticeLeaf14 {o g a h m k P C loss R c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (b0 : b = 0) (c0 : c = 0) (contra1 : k+3*C+7*i-4*c+1≤loss) (g0 : g = 0) (hM : m+4*c≤2*(o+2*g)) (hcP : P+j-1≤2*C) (hd : o+2*g+1≤m) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u1 : u = 1) (y1 : y = 1) : False := by
  linarith only [P1, b0, c0, contra1, g0, hM, hcP, hd, he, hk, hl, hr, i0, mn, oj, u1, y1]

private theorem latticeLeaf15 {o g a h m k P C loss d c i y j n u b : ℤ} (b0 : b = 0) (contra1 : k+3*C+7*i-4*c+1≤loss) (d0 : d = 0) (g1 : 1≤g) (hcP : P+j-1≤2*C) (he : a+h = 2*o+y) (hh : -i≤h) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hp : 0≤P) (hpy : o+y-1≤2*P) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (pa : 1≤a+d-i-m) (u1 : u = 1) (y1 : y = 1) : False := by
  linarith only [b0, contra1, d0, g1, hcP, he, hh, hk, hl, hp, hpy, i0, mn, oj, pa, u1, y1]

private theorem latticeLeaf16 {o g a h m k P C loss d c i y j n u b : ℤ} (b1 : b = 1) (c0 : c = 0) (contra1 : k+3*C+7*i-4*c+1≤loss) (d0 : d = 0) (hM : m+4*c≤2*(o+2*g)) (hcP : P+j-1≤2*C) (hd : o+2*g+1≤m) (he : a+h = 2*o+y) (hh : -i≤h) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hpy : o+y-1≤2*P) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (pa : 1≤a+d-i-m) (u1 : u = 1) : False := by
  linarith only [b1, c0, contra1, d0, hM, hcP, hd, he, hh, hk, hl, hpy, i0, mn, oj, pa, u1]

private theorem latticeLeaf17 {o g a h m k P C loss c i y j n u b : ℤ} (ac : a = 1) (b0 : b = 0) (c1 : c = 1) (contra1 : k+3*C+7*i-4*c+1≤loss) (g0 : g = 0) (hM : m+4*c≤2*(o+2*g)) (hc : 2≤h) (hcP : P+j-1≤2*C) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hp1 : j≤P) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) (y0 : y = 0) : False := by
  linarith only [ac, b0, c1, contra1, g0, hM, hc, hcP, he, hk, hl, hp1, i0, mn, oj, u0, y0]

private theorem latticeLeaf18 {o g a h m k P C loss R c i y j n u b : ℤ} (P0 : g-i-R≤P) (ac : a = 1) (b0 : b = 0) (c1 : c = 1) (contra1 : k+3*C+7*i-4*c+1≤loss) (hM : m+4*c≤2*(o+2*g)) (hc : 2≤h) (hcP : P+j-1≤2*C) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hp1 : j≤P) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) (y0 : y = 0) : False := by
  linarith only [P0, ac, b0, c1, contra1, hM, hc, hcP, he, hk, hl, hp1, hr, i0, mn, oj, u0, y0]

private theorem latticeLeaf19 {o g a h m k P C loss R c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (ac : a = 1) (b0 : b = 0) (c1 : c = 1) (contra1 : k+3*C+7*i-4*c+1≤loss) (hM : m+4*c≤2*(o+2*g)) (hc : 2≤h) (hcP : P+j-1≤2*C) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hp1 : j≤P) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) (y0 : y = 0) : False := by
  linarith only [P1, ac, b0, c1, contra1, hM, hc, hcP, he, hk, hl, hp1, hr, i0, mn, oj, u0, y0]

private theorem latticeLeaf20 {o g a h m k P C loss d c i y j n u b : ℤ} (ac : a = 1) (b0 : b = 0) (c1 : c = 1) (contra1 : k+3*C+7*i-4*c+1≤loss) (hM : m+4*c≤2*(o+2*g)) (hc : 2≤h) (hcP : P+j-1≤2*C) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hpy : o+y-1≤2*P) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (pb : 2*(d-i)+1≤h+2*d-i-m) (u0 : u = 0) : False := by
  linarith only [ac, b0, c1, contra1, hM, hc, hcP, he, hk, hl, hpy, i0, mn, oj, pb, u0]

private theorem latticeLeaf21 {o g a h m k P C loss c i y j n u b : ℤ} (ac : a = 1) (b1 : b = 1) (c1 : c = 1) (contra1 : k+3*C+7*i-4*c+1≤loss) (g0 : g = 0) (hM : m+4*c≤2*(o+2*g)) (hc : 2≤h) (hcP : P+j-1≤2*C) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hp1 : j≤P) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) (y0 : y = 0) : False := by
  linarith only [ac, b1, c1, contra1, g0, hM, hc, hcP, he, hk, hl, hp1, i0, mn, oj, u0, y0]

private theorem latticeLeaf22 {o g a h m k P C loss R c i y j n u b : ℤ} (P0 : g-i-R≤P) (ac : a = 1) (b1 : b = 1) (c1 : c = 1) (contra1 : k+3*C+7*i-4*c+1≤loss) (hM : m+4*c≤2*(o+2*g)) (hc : 2≤h) (hcP : P+j-1≤2*C) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hpy : o+y-1≤2*P) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) : False := by
  linarith only [P0, ac, b1, c1, contra1, hM, hc, hcP, he, hk, hl, hpy, hr, i0, mn, oj, u0]

private theorem latticeLeaf23 {o g a h m k P C loss d c i y j n u b : ℤ} (ac : a = 1) (b1 : b = 1) (c1 : c = 1) (contra1 : k+3*C+7*i-4*c+1≤loss) (hM : m+4*c≤2*(o+2*g)) (hc : 2≤h) (hcP : P+j-1≤2*C) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hpy : o+y-1≤2*P) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (pb : 2*(d-i)+1≤h+2*d-i-m) (u0 : u = 0) : False := by
  linarith only [ac, b1, c1, contra1, hM, hc, hcP, he, hk, hl, hpy, i0, mn, oj, pb, u0]

private theorem latticeLeaf24 {o g a m d c i : ℤ} (ac : a = 1) (c1 : c = 1) (d0 : d = 0) (hM : m+4*c≤2*(o+2*g)) (hd : o+2*g+1≤m) (i0 : i = 0) (pa : 1≤a+d-i-m) : False := by
  linarith only [ac, c1, d0, hM, hd, i0, pa]

private theorem latticeLeaf25 {o g a m k P C loss R d c i j n u b : ℤ} (P0 : g-i-R≤P) (b0 : b = 0) (c0 : c = 0) (contra1 : k+3*C+7*i-4*c+1≤loss) (d1 : d = 1) (hM : m+4*c≤2*(o+2*g)) (hcP : P+j-1≤2*C) (hd : o+2*g+1≤m) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (pa : 1≤a+d-i-m) (u0 : u = 0) : False := by
  linarith only [P0, b0, c0, contra1, d1, hM, hcP, hd, hk, hl, hr, i0, mn, oj, pa, u0]

private theorem latticeLeaf26 {o g a h m k P C loss d c i y j n u b : ℤ} (b0 : b = 0) (c0 : c = 0) (contra1 : k+3*C+7*i-4*c+1≤loss) (d1 : d = 1) (hM : m+4*c≤2*(o+2*g)) (hcP : P+j-1≤2*C) (hd : o+2*g+1≤m) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hpy : o+y-1≤2*P) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (pa : 1≤a+d-i-m) (pb : 2*(d-i)+1≤h+2*d-i-m) (u0 : u = 0) : False := by
  linarith only [b0, c0, contra1, d1, hM, hcP, hd, he, hk, hl, hpy, i0, mn, oj, pa, pb, u0]

private theorem latticeLeaf27 {o g a h m k P C loss d c i y j n u b : ℤ} (b1 : b = 1) (c0 : c = 0) (contra1 : k+3*C+7*i-4*c+1≤loss) (d1 : d = 1) (hM : m+4*c≤2*(o+2*g)) (hcP : P+j-1≤2*C) (hd : o+2*g+1≤m) (he : a+h = 2*o+y) (hh : -i≤h) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hpy : o+y-1≤2*P) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (pa : 1≤a+d-i-m) (u0 : u = 0) : False := by
  linarith only [b1, c0, contra1, d1, hM, hcP, hd, he, hh, hk, hl, hpy, i0, mn, oj, pa, u0]

private theorem latticeLeaf28 {o g a h m k Q C loss R d c i y j n u b : ℤ} (Q0 : o+g-a-R≤Q) (b0 : b = 0) (contra1 : k+3*C+7*i-4*c+1≤loss) (ha : 0≤a) (hcQ : Q+j-1≤2*C) (hd : o+2*g+1≤m) (he : a+h = 2*o+y) (hg : 0≤g) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (pb : 2*(d-i)+1≤h+2*d-i-m) (u1 : u = 1) (y0 : y = 0) : False := by
  linarith only [Q0, b0, contra1, ha, hcQ, hd, he, hg, hk, hl, hr, i0, mn, oj, pb, u1, y0]

private theorem latticeLeaf29 {o g a h m k Q C loss R d c i y j n u b : ℤ} (Q1 : 2*(o+g-a-R)-(o+2*g-n-a)-1≤2*Q) (b0 : b = 0) (contra1 : k+3*C+7*i-4*c+1≤loss) (ha : 0≤a) (hcQ : Q+j-1≤2*C) (hd : o+2*g+1≤m) (he : a+h = 2*o+y) (hg : 0≤g) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (pb : 2*(d-i)+1≤h+2*d-i-m) (u1 : u = 1) (y0 : y = 0) : False := by
  linarith only [Q1, b0, contra1, ha, hcQ, hd, he, hg, hk, hl, hr, i0, mn, oj, pb, u1, y0]

private theorem latticeLeaf30 {o g a h m k P C loss R d c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (b0 : b = 0) (contra1 : k+3*C+7*i-4*c+1≤loss) (ha : 0≤a) (hcP : P+j-1≤2*C) (hd : o+2*g+1≤m) (he : a+h = 2*o+y) (hg : 0≤g) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (pb : 2*(d-i)+1≤h+2*d-i-m) (u1 : u = 1) (y0 : y = 0) : False := by
  linarith only [P1, b0, contra1, ha, hcP, hd, he, hg, hk, hl, hr, i0, mn, oj, pb, u1, y0]

private theorem latticeLeaf31 {o g a m k P Q C loss R c i j n u b : ℤ} (P0 : g-i-R≤P) (Q0 : o+g-a-R≤Q) (b0 : b = 0) (c0 : c = 0) (contra1 : k+3*C+7*i-4*c+1≤loss) (g1 : 1≤g) (hM : m+4*c≤2*(o+2*g)) (hcP : P+j-1≤2*C) (hcQ : Q+j-1≤2*C) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (ho : -i≤o) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u1 : u = 1) : False := by
  first | omega | grind

private theorem latticeLeaf32 {o g a m k Q C loss R c i j n u b : ℤ} (Q1 : 2*(o+g-a-R)-(o+2*g-n-a)-1≤2*Q) (b0 : b = 0) (contra1 : k+3*C+7*i-4*c+1≤loss) (g1 : 1≤g) (hcQ : Q+j-1≤2*C) (hd : o+2*g+1≤m) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (ho : -i≤o) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u1 : u = 1) : False := by
  first | omega | grind

private theorem latticeLeaf33 {o g a h m k P C loss R c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (b0 : b = 0) (contra1 : k+3*C+7*i-4*c+1≤loss) (g1 : 1≤g) (hcP : P+j-1≤2*C) (hd : o+2*g+1≤m) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (ho : -i≤o) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u1 : u = 1) (y1 : y = 1) : False := by
  first | omega | grind

private theorem latticeLeaf34 {o g a h m k P C loss d c i y j n u b : ℤ} (b1 : b = 1) (contra1 : k+3*C+7*i-4*c+1≤loss) (ha : 0≤a) (hcP : P+j-1≤2*C) (he : a+h = 2*o+y) (hg : 0≤g) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hp : 0≤P) (hpy : o+y-1≤2*P) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (pb : 2*(d-i)+1≤h+2*d-i-m) (u1 : u = 1) (y0 : y = 0) : False := by
  linarith only [b1, contra1, ha, hcP, he, hg, hk, hl, hp, hpy, i0, mn, oj, pb, u1, y0]

private theorem latticeLeaf35 {o g a m k P C loss R c i j n u b : ℤ} (P0 : g-i-R≤P) (b1 : b = 1) (c0 : c = 0) (contra1 : k+3*C+7*i-4*c+1≤loss) (g1 : 1≤g) (hM : m+4*c≤2*(o+2*g)) (ha : 0≤a) (hcP : P+j-1≤2*C) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (ho : -i≤o) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u1 : u = 1) : False := by
  linarith only [P0, b1, c0, contra1, g1, hM, ha, hcP, hk, hl, ho, hr, i0, mn, oj, u1]

private theorem latticeLeaf36 {o g a h m k P C loss R c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (b1 : b = 1) (c0 : c = 0) (contra1 : k+3*C+7*i-4*c+1≤loss) (hM : m+4*c≤2*(o+2*g)) (hcP : P+j-1≤2*C) (hd : o+2*g+1≤m) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (ho : -i≤o) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u1 : u = 1) (y1 : y = 1) : False := by
  linarith only [P1, b1, c0, contra1, hM, hcP, hd, he, hk, hl, ho, hr, i0, mn, oj, u1, y1]

private theorem latticeLeaf37 {o g a m d c i : ℤ} (ac : a = 1) (c1 : c = 1) (d1 : d = 1) (hM : m+4*c≤2*(o+2*g)) (hd : o+2*g+1≤m) (i0 : i = 0) (pa : 1≤a+d-i-m) : False := by
  linarith only [ac, c1, d1, hM, hd, i0, pa]

private theorem latticeLeaf38 {o g a h m k P C loss d c i y j n u b : ℤ} (ac : a = 1) (b0 : b = 0) (c1 : c = 1) (contra1 : k+3*C+7*i-4*c+1≤loss) (hM : m+4*c≤2*(o+2*g)) (hcP : P+j-1≤2*C) (hd : o+2*g+1≤m) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hpy : o+y-1≤2*P) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (pb : 2*(d-i)+1≤h+2*d-i-m) (u1 : u = 1) : False := by
  linarith only [ac, b0, c1, contra1, hM, hcP, hd, he, hk, hl, hpy, i0, mn, oj, pb, u1]

private theorem latticeLeaf39 {o g a m k P C loss R c i j n u b : ℤ} (P0 : g-i-R≤P) (ac : a = 1) (b0 : b = 0) (c1 : c = 1) (contra1 : k+3*C+7*i-4*c+1≤loss) (hM : m+4*c≤2*(o+2*g)) (hcP : P+j-1≤2*C) (hd : o+2*g+1≤m) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u1 : u = 1) : False := by
  linarith only [P0, ac, b0, c1, contra1, hM, hcP, hd, hk, hl, hr, i0, mn, oj, u1]

private theorem latticeLeaf40 {o g a h m k P C loss R c i y j n u b : ℤ} (P0 : g-i-R≤P) (ac : a = 1) (b1 : b = 1) (c1 : c = 1) (contra1 : k+3*C+7*i-4*c+1≤loss) (hM : m+4*c≤2*(o+2*g)) (hc : 2≤h) (hcP : P+j-1≤2*C) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hpy : o+y-1≤2*P) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u1 : u = 1) : False := by
  linarith only [P0, ac, b1, c1, contra1, hM, hc, hcP, he, hk, hl, hpy, hr, i0, mn, oj, u1]

private theorem latticeLeaf41 {o g a h m k P C loss R c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (ac : a = 1) (b1 : b = 1) (c1 : c = 1) (contra1 : k+3*C+7*i-4*c+1≤loss) (hM : m+4*c≤2*(o+2*g)) (hc : 2≤h) (hcP : P+j-1≤2*C) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hpy : o+y-1≤2*P) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u1 : u = 1) : False := by
  linarith only [P1, ac, b1, c1, contra1, hM, hc, hcP, he, hk, hl, hpy, hr, i0, mn, oj, u1]

private theorem latticeLeaf42 {o g a h m k P C loss d c i y j n u b : ℤ} (b0 : b = 0) (c0 : c = 0) (contra1 : k+3*C+7*i-4*c+1≤loss) (d1 : d = 1) (hM : m+4*c≤2*(o+2*g)) (hcP : P+j-1≤2*C) (he : a+h = 2*o+y) (hh : -i≤h) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (ho : -i≤o) (hp : 0≤P) (hpy : o+y-1≤2*P) (i1 : i = 1) (mn : m = 2*n-b) (oj : o = 2*j+u) (pa : 1≤a+d-i-m) (u0 : u = 0) : False := by
  linarith only [b0, c0, contra1, d1, hM, hcP, he, hh, hk, hl, ho, hp, hpy, i1, mn, oj, pa, u0]

private theorem latticeLeaf43 {o g a h m k P C loss d c i y j n u b : ℤ} (b1 : b = 1) (c0 : c = 0) (contra1 : k+3*C+7*i-4*c+1≤loss) (d1 : d = 1) (hM : m+4*c≤2*(o+2*g)) (hcP : P+j-1≤2*C) (he : a+h = 2*o+y) (hh : -i≤h) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (ho : -i≤o) (hp1 : j≤P) (hpy : o+y-1≤2*P) (i1 : i = 1) (mn : m = 2*n-b) (oj : o = 2*j+u) (pa : 1≤a+d-i-m) (u0 : u = 0) : False := by
  linarith only [b1, c0, contra1, d1, hM, hcP, he, hh, hk, hl, ho, hp1, hpy, i1, mn, oj, pa, u0]

private theorem latticeLeaf44 {o g a h m k P C loss d c i y j n u b : ℤ} (b0 : b = 0) (c0 : c = 0) (contra1 : k+3*C+7*i-4*c+1≤loss) (hM : m+4*c≤2*(o+2*g)) (ha : 0≤a) (hcP : P+j-1≤2*C) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hp : 0≤P) (hpy : o+y-1≤2*P) (i1 : i = 1) (mn : m = 2*n-b) (oj : o = 2*j+u) (pb : 2*(d-i)+1≤h+2*d-i-m) (u1 : u = 1) (y0 : y = 0) : False := by
  linarith only [b0, c0, contra1, hM, ha, hcP, he, hk, hl, hp, hpy, i1, mn, oj, pb, u1, y0]

private theorem latticeLeaf45 {o g a m k P C loss R c i j n u b : ℤ} (P0 : g-i-R≤P) (b0 : b = 0) (c0 : c = 0) (contra1 : k+3*C+7*i-4*c+1≤loss) (g1 : 1≤g) (hM : m+4*c≤2*(o+2*g)) (ha : 0≤a) (hcP : P+j-1≤2*C) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (ho : -i≤o) (hr : o+2*g-m-i-a = 2*R) (i1 : i = 1) (mn : m = 2*n-b) (oj : o = 2*j+u) (u1 : u = 1) : False := by
  linarith only [P0, b0, c0, contra1, g1, hM, ha, hcP, hk, hl, ho, hr, i1, mn, oj, u1]

private theorem latticeLeaf46 {o g a h m k P C loss R c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (b0 : b = 0) (contra1 : k+3*C+7*i-4*c+1≤loss) (g1 : 1≤g) (hcP : P+j-1≤2*C) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hm : 0≤m) (ho : -i≤o) (hr : o+2*g-m-i-a = 2*R) (i1 : i = 1) (mn : m = 2*n-b) (oj : o = 2*j+u) (u1 : u = 1) (y1 : y = 1) : False := by
  linarith only [P1, b0, contra1, g1, hcP, he, hk, hl, hm, ho, hr, i1, mn, oj, u1, y1]

private theorem latticeLeaf47 {o g a h m k P C loss d c i y j n u b : ℤ} (b1 : b = 1) (c0 : c = 0) (contra1 : k+3*C+7*i-4*c+1≤loss) (hM : m+4*c≤2*(o+2*g)) (ha : 0≤a) (hcP : P+j-1≤2*C) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hp : 0≤P) (hpy : o+y-1≤2*P) (i1 : i = 1) (mn : m = 2*n-b) (oj : o = 2*j+u) (pb : 2*(d-i)+1≤h+2*d-i-m) (u1 : u = 1) (y0 : y = 0) : False := by
  linarith only [b1, c0, contra1, hM, ha, hcP, he, hk, hl, hp, hpy, i1, mn, oj, pb, u1, y0]

private theorem latticeLeaf48 {o g a m k P C loss R c i j n u b : ℤ} (P0 : g-i-R≤P) (b1 : b = 1) (c0 : c = 0) (contra1 : k+3*C+7*i-4*c+1≤loss) (hM : m+4*c≤2*(o+2*g)) (ha : 0≤a) (hcP : P+j-1≤2*C) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (ho : -i≤o) (hp : 0≤P) (hr : o+2*g-m-i-a = 2*R) (i1 : i = 1) (mn : m = 2*n-b) (oj : o = 2*j+u) (u1 : u = 1) : False := by
  linarith only [P0, b1, c0, contra1, hM, ha, hcP, hk, hl, ho, hp, hr, i1, mn, oj, u1]

private theorem latticeLeaf49 {o g a h m k P C loss R c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (b1 : b = 1) (contra1 : k+3*C+7*i-4*c+1≤loss) (g1 : 1≤g) (hcP : P+j-1≤2*C) (hd : o+2*g+1≤m) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (ho : -i≤o) (hr : o+2*g-m-i-a = 2*R) (i1 : i = 1) (mn : m = 2*n-b) (oj : o = 2*j+u) (u1 : u = 1) (y1 : y = 1) : False := by
  linarith only [P1, b1, contra1, g1, hcP, hd, he, hk, hl, ho, hr, i1, mn, oj, u1, y1]

private theorem latticeLeaf50 {i : ℤ} (i0 : i = 0) (i1 : i = 1) : False := by
  linarith only [i0, i1]

private theorem latticeLeaf51 {o g a m k P Q C loss R c i j n u b : ℤ} (P0 : g-i-R≤P) (Q0 : o+g-a-R≤Q) (b0 : b = 0) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g0 : g = 0) (hM : m+4*c≤2*(o+2*g)) (hcQ : Q+j-1≤2*C) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hp1 : j≤P) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) : False := by
  first | omega | grind

private theorem latticeLeaf52 {o g a m k P Q C loss R c i j n u b : ℤ} (P0 : g-i-R≤P) (Q1 : 2*(o+g-a-R)-(o+2*g-n-a)-1≤2*Q) (b0 : b = 0) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (hM : m+4*c≤2*(o+2*g)) (ha : 0≤a) (hcQ : Q+j-1≤2*C) (hg : 0≤g) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) : False := by
  first | omega | grind

private theorem latticeLeaf53 {o g a h m k P C loss R c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (b0 : b = 0) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g0 : g = 0) (hM : m+4*c≤2*(o+2*g)) (hcP : P+j-1≤2*C) (hd : o+2*g+1≤m) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) (y0 : y = 0) : False := by
  linarith only [P1, b0, c0, contra2, g0, hM, hcP, hd, he, hk, hl, hr, i0, mn, oj, u0, y0]

private theorem latticeLeaf54 {o g a m k P Q C loss R c i j n u b : ℤ} (P0 : g-i-R≤P) (Q0 : o+g-a-R≤Q) (b0 : b = 0) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g1 : 1≤g) (hM : m+4*c≤2*(o+2*g)) (ha : 0≤a) (hcQ : Q+j-1≤2*C) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) : False := by
  linarith only [P0, Q0, b0, c0, contra2, g1, hM, ha, hcQ, hk, hl, hr, i0, mn, oj, u0]

private theorem latticeLeaf55 {o g a m k P Q C loss R c i j n u b : ℤ} (P0 : g-i-R≤P) (Q1 : 2*(o+g-a-R)-(o+2*g-n-a)-1≤2*Q) (b0 : b = 0) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g1 : 1≤g) (hM : m+4*c≤2*(o+2*g)) (ha : 0≤a) (hcQ : Q+j-1≤2*C) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) : False := by
  first | omega | grind

private theorem latticeLeaf56 {o g a h m k P Q C loss R c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (Q0 : o+g-a-R≤Q) (b0 : b = 0) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g1 : 1≤g) (hM : m+4*c≤2*(o+2*g)) (hcQ : Q+j-1≤2*C) (he : a+h = 2*o+y) (hh : -i≤h) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (ho : -i≤o) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) (y0 : y = 0) : False := by
  first | omega | grind

private theorem latticeLeaf57 {o g a h m k P C loss R c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (b0 : b = 0) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (hM : m+4*c≤2*(o+2*g)) (hcP : P+j-1≤2*C) (hd : o+2*g+1≤m) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (ho : -i≤o) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) (y0 : y = 0) : False := by
  first | omega | grind

private theorem latticeLeaf58 {o g a h m k P Q C loss R d c i y j n u b : ℤ} (Q0 : o+g-a-R≤Q) (b0 : b = 0) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (ha : 0≤a) (hcQ : Q+j-1≤2*C) (he : a+h = 2*o+y) (hg : 0≤g) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hpy : o+y-1≤2*P) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (pb : 2*(d-i)+1≤h+2*d-i-m) (u0 : u = 0) (y1 : y = 1) : False := by
  first | omega | grind

private theorem latticeLeaf59 {o g a h m k P Q C loss R d c i y j n u b : ℤ} (Q1 : 2*(o+g-a-R)-(o+2*g-n-a)-1≤2*Q) (b0 : b = 0) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (ha : 0≤a) (hcQ : Q+j-1≤2*C) (he : a+h = 2*o+y) (hg : 0≤g) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hpy : o+y-1≤2*P) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (pb : 2*(d-i)+1≤h+2*d-i-m) (u0 : u = 0) (y1 : y = 1) : False := by
  first | omega | grind

private theorem latticeLeaf60 {o g a h m k P C loss R c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (b0 : b = 0) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g0 : g = 0) (hM : m+4*c≤2*(o+2*g)) (hcP : P+j-1≤2*C) (hd : o+2*g+1≤m) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) (y1 : y = 1) : False := by
  linarith only [P1, b0, c0, contra2, g0, hM, hcP, hd, he, hk, hl, hr, i0, mn, oj, u0, y1]

private theorem latticeLeaf61 {o g a h m k P C loss R d c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (b0 : b = 0) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g1 : 1≤g) (ha : 0≤a) (hcP : P+j-1≤2*C) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hpy : o+y-1≤2*P) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (pb : 2*(d-i)+1≤h+2*d-i-m) (u0 : u = 0) (y1 : y = 1) : False := by
  linarith only [P1, b0, c0, contra2, g1, ha, hcP, he, hk, hl, hpy, hr, i0, mn, oj, pb, u0, y1]

private theorem latticeLeaf62 {o g a m k P Q C loss R c i j n u b : ℤ} (P0 : g-i-R≤P) (Q0 : o+g-a-R≤Q) (b1 : b = 1) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g0 : g = 0) (hM : m+4*c≤2*(o+2*g)) (hcQ : Q+j-1≤2*C) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hp1 : j≤P) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) : False := by
  linarith only [P0, Q0, b1, c0, contra2, g0, hM, hcQ, hk, hl, hp1, hr, i0, mn, oj, u0]

private theorem latticeLeaf63 {o g a m k P Q C loss R c i j n u b : ℤ} (P0 : g-i-R≤P) (Q1 : 2*(o+g-a-R)-(o+2*g-n-a)-1≤2*Q) (b1 : b = 1) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (hM : m+4*c≤2*(o+2*g)) (ha : 0≤a) (hcQ : Q+j-1≤2*C) (hg : 0≤g) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) : False := by
  linarith only [P0, Q1, b1, c0, contra2, hM, ha, hcQ, hg, hk, hl, hr, i0, mn, oj, u0]

private theorem latticeLeaf64 {o g a h m k P Q C loss R c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (b1 : b = 1) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g0 : g = 0) (hM : m+4*c≤2*(o+2*g)) (hcQ : Q+j-1≤2*C) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hp1 : j≤P) (hq1 : j≤Q) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) (y0 : y = 0) : False := by
  linarith only [P1, b1, c0, contra2, g0, hM, hcQ, he, hk, hl, hp1, hq1, hr, i0, mn, oj, u0, y0]

private theorem latticeLeaf65 {o g a m k P Q C loss R c i j n u b : ℤ} (P0 : g-i-R≤P) (Q0 : o+g-a-R≤Q) (b1 : b = 1) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g1 : 1≤g) (hM : m+4*c≤2*(o+2*g)) (ha : 0≤a) (hcQ : Q+j-1≤2*C) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) : False := by
  linarith only [P0, Q0, b1, c0, contra2, g1, hM, ha, hcQ, hk, hl, hr, i0, mn, oj, u0]

private theorem latticeLeaf66 {o g a h m k P Q C loss R c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (b1 : b = 1) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (hM : m+4*c≤2*(o+2*g)) (ha : 0≤a) (hcP : P+j-1≤2*C) (hcQ : Q+j-1≤2*C) (he : a+h = 2*o+y) (hh : -i≤h) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hq1 : j≤Q) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) (y0 : y = 0) : False := by
  linarith only [P1, b1, c0, contra2, hM, ha, hcP, hcQ, he, hh, hk, hl, hq1, hr, i0, mn, oj, u0, y0]

private theorem latticeLeaf67 {o g a h m k P Q C loss R c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (b1 : b = 1) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (hM : m+4*c≤2*(o+2*g)) (hcP : P+j-1≤2*C) (hcQ : Q+j-1≤2*C) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (ho : -i≤o) (hq1 : j≤Q) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) (y1 : y = 1) : False := by
  linarith only [P1, b1, c0, contra2, hM, hcP, hcQ, he, hk, hl, ho, hq1, hr, i0, mn, oj, u0, y1]

private theorem latticeLeaf68 {o g a m k P C loss R d c i j n u b : ℤ} (P0 : g-i-R≤P) (b0 : b = 0) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (d0 : d = 0) (hM : m+4*c≤2*(o+2*g)) (hcP : P+j-1≤2*C) (hd : o+2*g+1≤m) (hg : 0≤g) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (pa : 1≤a+d-i-m) (u1 : u = 1) : False := by
  linarith only [P0, b0, c0, contra2, d0, hM, hcP, hd, hg, hk, hl, hr, i0, mn, oj, pa, u1]

private theorem latticeLeaf69 {o g a h m k P C loss R c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (b0 : b = 0) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g0 : g = 0) (hM : m+4*c≤2*(o+2*g)) (hcP : P+j-1≤2*C) (hd : o+2*g+1≤m) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u1 : u = 1) (y1 : y = 1) : False := by
  linarith only [P1, b0, c0, contra2, g0, hM, hcP, hd, he, hk, hl, hr, i0, mn, oj, u1, y1]

private theorem latticeLeaf70 {o g a h m k P C loss R d c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (b0 : b = 0) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (d0 : d = 0) (g1 : 1≤g) (hcP : P+j-1≤2*C) (he : a+h = 2*o+y) (hh : -i≤h) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (ho : -i≤o) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (pa : 1≤a+d-i-m) (u1 : u = 1) (y1 : y = 1) : False := by
  linarith only [P1, b0, c0, contra2, d0, g1, hcP, he, hh, hk, hl, ho, hr, i0, mn, oj, pa, u1, y1]

private theorem latticeLeaf71 {o g a m k P C loss R d c i j n u b : ℤ} (P0 : g-i-R≤P) (b1 : b = 1) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (d0 : d = 0) (hM : m+4*c≤2*(o+2*g)) (hcP : P+j-1≤2*C) (hd : o+2*g+1≤m) (hg : 0≤g) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (pa : 1≤a+d-i-m) (u1 : u = 1) : False := by
  linarith only [P0, b1, c0, contra2, d0, hM, hcP, hd, hg, hk, hl, hr, i0, mn, oj, pa, u1]

private theorem latticeLeaf72 {o g a h m k P C loss R c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (b1 : b = 1) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g0 : g = 0) (hM : m+4*c≤2*(o+2*g)) (hcP : P+j-1≤2*C) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hpy : o+y-1≤2*P) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u1 : u = 1) (y1 : y = 1) : False := by
  linarith only [P1, b1, c0, contra2, g0, hM, hcP, he, hk, hl, hpy, hr, i0, mn, oj, u1, y1]

private theorem latticeLeaf73 {o g a h m k P C loss R c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (b1 : b = 1) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g1 : 1≤g) (hM : m+4*c≤2*(o+2*g)) (hcP : P+j-1≤2*C) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (ho : -i≤o) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u1 : u = 1) (y1 : y = 1) : False := by
  linarith only [P1, b1, c0, contra2, g1, hM, hcP, he, hk, hl, ho, hr, i0, mn, oj, u1, y1]

private theorem latticeLeaf74 {o g a m k P Q C loss R c i j n u b : ℤ} (Q0 : o+g-a-R≤Q) (ac : a = 1) (b0 : b = 0) (c1 : c = 1) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g0 : g = 0) (hM : m+4*c≤2*(o+2*g)) (hcQ : Q+j-1≤2*C) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hp1 : j≤P) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) : False := by
  linarith only [Q0, ac, b0, c1, contra2, g0, hM, hcQ, hk, hl, hp1, hr, i0, mn, oj, u0]

private theorem latticeLeaf75 {o g a m k P Q C loss R c i j n u b : ℤ} (Q1 : 2*(o+g-a-R)-(o+2*g-n-a)-1≤2*Q) (b0 : b = 0) (c1 : c = 1) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g0 : g = 0) (hM : m+4*c≤2*(o+2*g)) (hcQ : Q+j-1≤2*C) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hp1 : j≤P) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) : False := by
  linarith only [Q1, b0, c1, contra2, g0, hM, hcQ, hk, hl, hp1, hr, i0, mn, oj, u0]

private theorem latticeLeaf76 {o g a h m k P C loss R c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (ac : a = 1) (b0 : b = 0) (c1 : c = 1) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (hM : m+4*c≤2*(o+2*g)) (hc : 2≤h) (hcP : P+j-1≤2*C) (hd : o+2*g+1≤m) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) (y0 : y = 0) : False := by
  linarith only [P1, ac, b0, c1, contra2, hM, hc, hcP, hd, he, hk, hl, hr, i0, mn, oj, u0, y0]

private theorem latticeLeaf77 {o g a m k P Q C loss R c i j n u b : ℤ} (P0 : g-i-R≤P) (Q0 : o+g-a-R≤Q) (ac : a = 1) (b0 : b = 0) (c1 : c = 1) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (hM : m+4*c≤2*(o+2*g)) (hcQ : Q+j-1≤2*C) (hg : 0≤g) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) : False := by
  linarith only [P0, Q0, ac, b0, c1, contra2, hM, hcQ, hg, hk, hl, hr, i0, mn, oj, u0]

private theorem latticeLeaf78 {o g a m k P Q C loss R c i j n u b : ℤ} (P0 : g-i-R≤P) (Q1 : 2*(o+g-a-R)-(o+2*g-n-a)-1≤2*Q) (ac : a = 1) (b0 : b = 0) (c1 : c = 1) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g1 : 1≤g) (hM : m+4*c≤2*(o+2*g)) (hcQ : Q+j-1≤2*C) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) : False := by
  linarith only [P0, Q1, ac, b0, c1, contra2, g1, hM, hcQ, hk, hl, hr, i0, mn, oj, u0]

private theorem latticeLeaf79 {o g a h m k P C loss R c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (b0 : b = 0) (c1 : c = 1) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g0 : g = 0) (hM : m+4*c≤2*(o+2*g)) (hcP : P+j-1≤2*C) (hd : o+2*g+1≤m) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (ho : -i≤o) (hr : o+2*g-m-i-a = 2*R) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) (y1 : y = 1) : False := by
  linarith only [P1, b0, c1, contra2, g0, hM, hcP, hd, he, hk, hl, ho, hr, mn, oj, u0, y1]

private theorem latticeLeaf80 {o g a h m k P C loss R c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (ac : a = 1) (b0 : b = 0) (c1 : c = 1) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (hM : m+4*c≤2*(o+2*g)) (hc : 2≤h) (hcP : P+j-1≤2*C) (hd : o+2*g+1≤m) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) (y1 : y = 1) : False := by
  linarith only [P1, ac, b0, c1, contra2, hM, hc, hcP, hd, he, hk, hl, hr, i0, mn, oj, u0, y1]

private theorem latticeLeaf81 {o g a m k P Q C loss R c i j n u b : ℤ} (Q0 : o+g-a-R≤Q) (ac : a = 1) (b1 : b = 1) (c1 : c = 1) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g0 : g = 0) (hM : m+4*c≤2*(o+2*g)) (hcQ : Q+j-1≤2*C) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hp1 : j≤P) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) : False := by
  linarith only [Q0, ac, b1, c1, contra2, g0, hM, hcQ, hk, hl, hp1, hr, i0, mn, oj, u0]

private theorem latticeLeaf82 {o g a m k P Q C loss R c i j n u b : ℤ} (Q1 : 2*(o+g-a-R)-(o+2*g-n-a)-1≤2*Q) (b1 : b = 1) (c1 : c = 1) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g0 : g = 0) (hM : m+4*c≤2*(o+2*g)) (hcQ : Q+j-1≤2*C) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hp1 : j≤P) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) : False := by
  linarith only [Q1, b1, c1, contra2, g0, hM, hcQ, hk, hl, hp1, hr, i0, mn, oj, u0]

private theorem latticeLeaf83 {o g a h m k P C loss R c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (ac : a = 1) (b1 : b = 1) (c1 : c = 1) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (hM : m+4*c≤2*(o+2*g)) (hc : 2≤h) (hcP : P+j-1≤2*C) (hd : o+2*g+1≤m) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) (y0 : y = 0) : False := by
  linarith only [P1, ac, b1, c1, contra2, hM, hc, hcP, hd, he, hk, hl, hr, i0, mn, oj, u0, y0]

private theorem latticeLeaf84 {o g a m k P Q C loss R c i j n u b : ℤ} (P0 : g-i-R≤P) (Q0 : o+g-a-R≤Q) (ac : a = 1) (b1 : b = 1) (c1 : c = 1) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g1 : 1≤g) (hM : m+4*c≤2*(o+2*g)) (hcQ : Q+j-1≤2*C) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) : False := by
  linarith only [P0, Q0, ac, b1, c1, contra2, g1, hM, hcQ, hk, hl, hr, i0, mn, oj, u0]

private theorem latticeLeaf85 {o g a m k P Q C loss R c i j n u b : ℤ} (P0 : g-i-R≤P) (Q1 : 2*(o+g-a-R)-(o+2*g-n-a)-1≤2*Q) (ac : a = 1) (b1 : b = 1) (c1 : c = 1) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g1 : 1≤g) (hM : m+4*c≤2*(o+2*g)) (hcQ : Q+j-1≤2*C) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) : False := by
  linarith only [P0, Q1, ac, b1, c1, contra2, g1, hM, hcQ, hk, hl, hr, i0, mn, oj, u0]

private theorem latticeLeaf86 {o g a h m k P C loss R c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (ac : a = 1) (b1 : b = 1) (c1 : c = 1) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (hM : m+4*c≤2*(o+2*g)) (hc : 2≤h) (hcP : P+j-1≤2*C) (hd : o+2*g+1≤m) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) (y1 : y = 1) : False := by
  linarith only [P1, ac, b1, c1, contra2, hM, hc, hcP, hd, he, hk, hl, hr, i0, mn, oj, u0, y1]

private theorem latticeLeaf87 {o g a m k P C loss R d c i j n u b : ℤ} (P0 : g-i-R≤P) (b0 : b = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (d1 : d = 1) (hM : m+4*c≤2*(o+2*g)) (hcP : P+j-1≤2*C) (hd : o+2*g+1≤m) (hg : 0≤g) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (ho : -i≤o) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (pa : 1≤a+d-i-m) (u0 : u = 0) : False := by
  linarith only [P0, b0, contra2, d1, hM, hcP, hd, hg, hk, hl, ho, hr, i0, mn, oj, pa, u0]

private theorem latticeLeaf88 {o g a h m d i y : ℤ} (d1 : d = 1) (hd : o+2*g+1≤m) (he : a+h = 2*o+y) (hg : 0≤g) (pa : 1≤a+d-i-m) (pb : 2*(d-i)+1≤h+2*d-i-m) (y1 : y = 1) : False := by
  linarith only [d1, hd, he, hg, pa, pb, y1]

private theorem latticeLeaf89 {o g a m k P C loss R d c i j n u b : ℤ} (P0 : g-i-R≤P) (b1 : b = 1) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (d1 : d = 1) (hM : m+4*c≤2*(o+2*g)) (hcP : P+j-1≤2*C) (hd : o+2*g+1≤m) (hg : 0≤g) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (ho : -i≤o) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (pa : 1≤a+d-i-m) (u0 : u = 0) : False := by
  linarith only [P0, b1, contra2, d1, hM, hcP, hd, hg, hk, hl, ho, hr, i0, mn, oj, pa, u0]

private theorem latticeLeaf90 {o g a h m k P Q C loss R d c i y j n u b : ℤ} (Q0 : o+g-a-R≤Q) (b0 : b = 0) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (ha : 0≤a) (hcQ : Q+j-1≤2*C) (he : a+h = 2*o+y) (hg : 0≤g) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hp1 : j≤P) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (pb : 2*(d-i)+1≤h+2*d-i-m) (u1 : u = 1) (y0 : y = 0) : False := by
  linarith only [Q0, b0, c0, contra2, ha, hcQ, he, hg, hk, hl, hp1, hr, i0, mn, oj, pb, u1, y0]

private theorem latticeLeaf91 {o g a h m k P Q C loss R d c i y j n u b : ℤ} (Q1 : 2*(o+g-a-R)-(o+2*g-n-a)-1≤2*Q) (b0 : b = 0) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (ha : 0≤a) (hcQ : Q+j-1≤2*C) (he : a+h = 2*o+y) (hg : 0≤g) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hpy : o+y-1≤2*P) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (pb : 2*(d-i)+1≤h+2*d-i-m) (u1 : u = 1) (y0 : y = 0) : False := by
  first | omega | grind

private theorem latticeLeaf92 {o g a h m k P Q C loss R d c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (b0 : b = 0) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (ha : 0≤a) (hcQ : Q+j-1≤2*C) (hd : o+2*g+1≤m) (he : a+h = 2*o+y) (hg : 0≤g) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hq1 : j≤Q) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (pb : 2*(d-i)+1≤h+2*d-i-m) (u1 : u = 1) (y0 : y = 0) : False := by
  linarith only [P1, b0, c0, contra2, ha, hcQ, hd, he, hg, hk, hl, hq1, hr, i0, mn, oj, pb, u1, y0]

private theorem latticeLeaf93 {o g a m k P Q C loss R c i j n u b : ℤ} (P0 : g-i-R≤P) (Q0 : o+g-a-R≤Q) (b0 : b = 0) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g1 : 1≤g) (hM : m+4*c≤2*(o+2*g)) (ha : 0≤a) (hcQ : Q+j-1≤2*C) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u1 : u = 1) : False := by
  first | omega | grind

private theorem latticeLeaf94 {o g a m k P Q C loss R c i j n u b : ℤ} (P0 : g-i-R≤P) (Q1 : 2*(o+g-a-R)-(o+2*g-n-a)-1≤2*Q) (b0 : b = 0) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g1 : 1≤g) (hM : m+4*c≤2*(o+2*g)) (ha : 0≤a) (hcQ : Q+j-1≤2*C) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u1 : u = 1) : False := by
  first | omega | grind

private theorem latticeLeaf95 {o g a h m k P C loss R c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (b0 : b = 0) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g1 : 1≤g) (hM : m+4*c≤2*(o+2*g)) (hcP : P+j-1≤2*C) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (ho : -i≤o) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u1 : u = 1) (y1 : y = 1) : False := by
  first | omega | grind

private theorem latticeLeaf96 {o g a h m k P Q C loss R d c i y j n u b : ℤ} (P0 : g-i-R≤P) (Q0 : o+g-a-R≤Q) (b1 : b = 1) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (ha : 0≤a) (hcQ : Q+j-1≤2*C) (he : a+h = 2*o+y) (hg : 0≤g) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (pb : 2*(d-i)+1≤h+2*d-i-m) (u1 : u = 1) (y0 : y = 0) : False := by
  linarith only [P0, Q0, b1, c0, contra2, ha, hcQ, he, hg, hk, hl, hr, i0, mn, oj, pb, u1, y0]

private theorem latticeLeaf97 {o g a h m k P Q C loss R d c i y j n u b : ℤ} (P0 : g-i-R≤P) (Q1 : 2*(o+g-a-R)-(o+2*g-n-a)-1≤2*Q) (b1 : b = 1) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (ha : 0≤a) (hcQ : Q+j-1≤2*C) (he : a+h = 2*o+y) (hg : 0≤g) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (pb : 2*(d-i)+1≤h+2*d-i-m) (u1 : u = 1) (y0 : y = 0) : False := by
  linarith only [P0, Q1, b1, c0, contra2, ha, hcQ, he, hg, hk, hl, hr, i0, mn, oj, pb, u1, y0]

private theorem latticeLeaf98 {o g a h m k P Q C loss R d c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (b1 : b = 1) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (ha : 0≤a) (hcQ : Q+j-1≤2*C) (he : a+h = 2*o+y) (hg : 0≤g) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hpy : o+y-1≤2*P) (hq1 : j≤Q) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (pb : 2*(d-i)+1≤h+2*d-i-m) (u1 : u = 1) (y0 : y = 0) : False := by
  linarith only [P1, b1, c0, contra2, ha, hcQ, he, hg, hk, hl, hpy, hq1, hr, i0, mn, oj, pb, u1, y0]

private theorem latticeLeaf99 {o g a m k P Q C loss R c i j n u b : ℤ} (P0 : g-i-R≤P) (Q0 : o+g-a-R≤Q) (b1 : b = 1) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g1 : 1≤g) (hM : m+4*c≤2*(o+2*g)) (ha : 0≤a) (hcQ : Q+j-1≤2*C) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u1 : u = 1) : False := by
  linarith only [P0, Q0, b1, c0, contra2, g1, hM, ha, hcQ, hk, hl, hr, i0, mn, oj, u1]

private theorem latticeLeaf100 {o g a m k P Q C loss R c i j n u b : ℤ} (P0 : g-i-R≤P) (Q1 : 2*(o+g-a-R)-(o+2*g-n-a)-1≤2*Q) (b1 : b = 1) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g1 : 1≤g) (hM : m+4*c≤2*(o+2*g)) (ha : 0≤a) (hcQ : Q+j-1≤2*C) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u1 : u = 1) : False := by
  linarith only [P0, Q1, b1, c0, contra2, g1, hM, ha, hcQ, hk, hl, hr, i0, mn, oj, u1]

private theorem latticeLeaf101 {o g a m k P Q C loss R c i y j n u b : ℤ} (Q0 : o+g-a-R≤Q) (ac : a = 1) (b0 : b = 0) (c1 : c = 1) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g0 : g = 0) (hM : m+4*c≤2*(o+2*g)) (hcQ : Q+j-1≤2*C) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hpy : o+y-1≤2*P) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u1 : u = 1) (y0 : y = 0) : False := by
  linarith only [Q0, ac, b0, c1, contra2, g0, hM, hcQ, hk, hl, hpy, hr, i0, mn, oj, u1, y0]

private theorem latticeLeaf102 {o g a m k P Q C loss R c i y j n u b : ℤ} (Q1 : 2*(o+g-a-R)-(o+2*g-n-a)-1≤2*Q) (b0 : b = 0) (c1 : c = 1) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g0 : g = 0) (hM : m+4*c≤2*(o+2*g)) (hcQ : Q+j-1≤2*C) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hpy : o+y-1≤2*P) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u1 : u = 1) (y0 : y = 0) : False := by
  linarith only [Q1, b0, c1, contra2, g0, hM, hcQ, hk, hl, hpy, hr, i0, mn, oj, u1, y0]

private theorem latticeLeaf103 {o g a h m k P Q C loss R c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (b0 : b = 0) (c1 : c = 1) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g0 : g = 0) (hM : m+4*c≤2*(o+2*g)) (hcQ : Q+j-1≤2*C) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hpy : o+y-1≤2*P) (hq1 : j≤Q) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u1 : u = 1) (y0 : y = 0) : False := by
  linarith only [P1, b0, c1, contra2, g0, hM, hcQ, he, hk, hl, hpy, hq1, hr, i0, mn, oj, u1, y0]

private theorem latticeLeaf104 {o g a m k P Q C loss R c i j n u b : ℤ} (P0 : g-i-R≤P) (Q0 : o+g-a-R≤Q) (ac : a = 1) (b0 : b = 0) (c1 : c = 1) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g1 : 1≤g) (hM : m+4*c≤2*(o+2*g)) (hcQ : Q+j-1≤2*C) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u1 : u = 1) : False := by
  linarith only [P0, Q0, ac, b0, c1, contra2, g1, hM, hcQ, hk, hl, hr, i0, mn, oj, u1]

private theorem latticeLeaf105 {o g a m k P Q C loss R c i y j n u b : ℤ} (P0 : g-i-R≤P) (Q1 : 2*(o+g-a-R)-(o+2*g-n-a)-1≤2*Q) (ac : a = 1) (b0 : b = 0) (c1 : c = 1) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (hM : m+4*c≤2*(o+2*g)) (hcQ : Q+j-1≤2*C) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hpy : o+y-1≤2*P) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u1 : u = 1) (y1 : y = 1) : False := by
  linarith only [P0, Q1, ac, b0, c1, contra2, hM, hcQ, hk, hl, hpy, hr, i0, mn, oj, u1, y1]

private theorem latticeLeaf106 {o g a h m k P C loss R c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (b0 : b = 0) (c1 : c = 1) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (hM : m+4*c≤2*(o+2*g)) (hcP : P+j-1≤2*C) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hpy : o+y-1≤2*P) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oc : 1≤o) (oj : o = 2*j+u) (u1 : u = 1) (y1 : y = 1) : False := by
  linarith only [P1, b0, c1, contra2, hM, hcP, he, hk, hl, hpy, hr, i0, mn, oc, oj, u1, y1]

private theorem latticeLeaf107 {o g a m k P Q C loss R c i y j n u b : ℤ} (Q0 : o+g-a-R≤Q) (ac : a = 1) (b1 : b = 1) (c1 : c = 1) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g0 : g = 0) (hM : m+4*c≤2*(o+2*g)) (hcQ : Q+j-1≤2*C) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hpy : o+y-1≤2*P) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u1 : u = 1) (y0 : y = 0) : False := by
  linarith only [Q0, ac, b1, c1, contra2, g0, hM, hcQ, hk, hl, hpy, hr, i0, mn, oj, u1, y0]

private theorem latticeLeaf108 {o g a m k P Q C loss R c i y j n u b : ℤ} (Q1 : 2*(o+g-a-R)-(o+2*g-n-a)-1≤2*Q) (b1 : b = 1) (c1 : c = 1) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g0 : g = 0) (hM : m+4*c≤2*(o+2*g)) (hcQ : Q+j-1≤2*C) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hpy : o+y-1≤2*P) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u1 : u = 1) (y0 : y = 0) : False := by
  linarith only [Q1, b1, c1, contra2, g0, hM, hcQ, hk, hl, hpy, hr, i0, mn, oj, u1, y0]

private theorem latticeLeaf109 {o g a h m k P Q C loss R c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (b1 : b = 1) (c1 : c = 1) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g0 : g = 0) (hM : m+4*c≤2*(o+2*g)) (hcQ : Q+j-1≤2*C) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hpy : o+y-1≤2*P) (hq1 : j≤Q) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u1 : u = 1) (y0 : y = 0) : False := by
  linarith only [P1, b1, c1, contra2, g0, hM, hcQ, he, hk, hl, hpy, hq1, hr, i0, mn, oj, u1, y0]

private theorem latticeLeaf110 {o g a m k P Q C loss R c i y j n u b : ℤ} (P0 : g-i-R≤P) (Q0 : o+g-a-R≤Q) (ac : a = 1) (b1 : b = 1) (c1 : c = 1) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (hM : m+4*c≤2*(o+2*g)) (hcQ : Q+j-1≤2*C) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hpy : o+y-1≤2*P) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u1 : u = 1) (y1 : y = 1) : False := by
  linarith only [P0, Q0, ac, b1, c1, contra2, hM, hcQ, hk, hl, hpy, hr, i0, mn, oj, u1, y1]

private theorem latticeLeaf111 {o g a m k P Q C loss R c i j n u b : ℤ} (P0 : g-i-R≤P) (Q1 : 2*(o+g-a-R)-(o+2*g-n-a)-1≤2*Q) (ac : a = 1) (b1 : b = 1) (c1 : c = 1) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g1 : 1≤g) (hM : m+4*c≤2*(o+2*g)) (hcQ : Q+j-1≤2*C) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oj : o = 2*j+u) (u1 : u = 1) : False := by
  linarith only [P0, Q1, ac, b1, c1, contra2, g1, hM, hcQ, hk, hl, hr, i0, mn, oj, u1]

private theorem latticeLeaf112 {o g a h m k P C loss R c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (b1 : b = 1) (c1 : c = 1) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (hM : m+4*c≤2*(o+2*g)) (hcP : P+j-1≤2*C) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hpy : o+y-1≤2*P) (hr : o+2*g-m-i-a = 2*R) (i0 : i = 0) (mn : m = 2*n-b) (oc : 1≤o) (oj : o = 2*j+u) (u1 : u = 1) (y1 : y = 1) : False := by
  linarith only [P1, b1, c1, contra2, hM, hcP, he, hk, hl, hpy, hr, i0, mn, oc, oj, u1, y1]

private theorem latticeLeaf113 {o g a m k P C loss R d c i j n u b : ℤ} (P0 : g-i-R≤P) (b0 : b = 0) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (d1 : d = 1) (g0 : g = 0) (hM : m+4*c≤2*(o+2*g)) (hcP : P+j-1≤2*C) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hp1 : j≤P) (hr : o+2*g-m-i-a = 2*R) (i1 : i = 1) (mn : m = 2*n-b) (oj : o = 2*j+u) (pa : 1≤a+d-i-m) (u0 : u = 0) : False := by
  linarith only [P0, b0, c0, contra2, d1, g0, hM, hcP, hk, hl, hp1, hr, i1, mn, oj, pa, u0]

private theorem latticeLeaf114 {o g a h m k P C loss R c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (b0 : b = 0) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g0 : g = 0) (hM : m+4*c≤2*(o+2*g)) (hcP : P+j-1≤2*C) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hp1 : j≤P) (hr : o+2*g-m-i-a = 2*R) (i1 : i = 1) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) (y0 : y = 0) : False := by
  linarith only [P1, b0, c0, contra2, g0, hM, hcP, he, hk, hl, hp1, hr, i1, mn, oj, u0, y0]

private theorem latticeLeaf115 {o g a m k P C loss R d c i j n u b : ℤ} (P0 : g-i-R≤P) (b1 : b = 1) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (d1 : d = 1) (hM : m+4*c≤2*(o+2*g)) (hcP : P+j-1≤2*C) (hd : o+2*g+1≤m) (hg : 0≤g) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (ho : -i≤o) (hr : o+2*g-m-i-a = 2*R) (i1 : i = 1) (mn : m = 2*n-b) (oj : o = 2*j+u) (pa : 1≤a+d-i-m) (u0 : u = 0) : False := by
  linarith only [P0, b1, contra2, d1, hM, hcP, hd, hg, hk, hl, ho, hr, i1, mn, oj, pa, u0]

private theorem latticeLeaf116 {o g a h m k P C loss R c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (b1 : b = 1) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g0 : g = 0) (hM : m+4*c≤2*(o+2*g)) (hcP : P+j-1≤2*C) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hp1 : j≤P) (hr : o+2*g-m-i-a = 2*R) (i1 : i = 1) (mn : m = 2*n-b) (oj : o = 2*j+u) (u0 : u = 0) (y0 : y = 0) : False := by
  linarith only [P1, b1, c0, contra2, g0, hM, hcP, he, hk, hl, hp1, hr, i1, mn, oj, u0, y0]

private theorem latticeLeaf117 {o g a h m k P Q C loss R d c i y j n u b : ℤ} (Q0 : o+g-a-R≤Q) (b0 : b = 0) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g0 : g = 0) (hM : m+4*c≤2*(o+2*g)) (hcQ : Q+j-1≤2*C) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hpy : o+y-1≤2*P) (hr : o+2*g-m-i-a = 2*R) (i1 : i = 1) (mn : m = 2*n-b) (oj : o = 2*j+u) (pb : 2*(d-i)+1≤h+2*d-i-m) (u1 : u = 1) (y0 : y = 0) : False := by
  linarith only [Q0, b0, c0, contra2, g0, hM, hcQ, he, hk, hl, hpy, hr, i1, mn, oj, pb, u1, y0]

private theorem latticeLeaf118 {o g a h m k P Q C loss R d c i y j n u b : ℤ} (Q1 : 2*(o+g-a-R)-(o+2*g-n-a)-1≤2*Q) (b0 : b = 0) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (ha : 0≤a) (hcQ : Q+j-1≤2*C) (he : a+h = 2*o+y) (hg : 0≤g) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hpy : o+y-1≤2*P) (hr : o+2*g-m-i-a = 2*R) (i1 : i = 1) (mn : m = 2*n-b) (oj : o = 2*j+u) (pb : 2*(d-i)+1≤h+2*d-i-m) (u1 : u = 1) (y0 : y = 0) : False := by
  first | omega | grind

private theorem latticeLeaf119 {o g a h m k P C loss R d c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (b0 : b = 0) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (hM : m+4*c≤2*(o+2*g)) (ha : 0≤a) (hcP : P+j-1≤2*C) (hd : o+2*g+1≤m) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i1 : i = 1) (mn : m = 2*n-b) (oj : o = 2*j+u) (pb : 2*(d-i)+1≤h+2*d-i-m) (u1 : u = 1) (y0 : y = 0) : False := by
  linarith only [P1, b0, c0, contra2, hM, ha, hcP, hd, he, hk, hl, hr, i1, mn, oj, pb, u1, y0]

private theorem latticeLeaf120 {o g a m k P Q C loss R c i j n u b : ℤ} (P0 : g-i-R≤P) (Q0 : o+g-a-R≤Q) (b0 : b = 0) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g1 : 1≤g) (hM : m+4*c≤2*(o+2*g)) (ha : 0≤a) (hcQ : Q+j-1≤2*C) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i1 : i = 1) (mn : m = 2*n-b) (oj : o = 2*j+u) (u1 : u = 1) : False := by
  linarith only [P0, Q0, b0, c0, contra2, g1, hM, ha, hcQ, hk, hl, hr, i1, mn, oj, u1]

private theorem latticeLeaf121 {o g a m k P Q C loss R c i j n u b : ℤ} (P0 : g-i-R≤P) (Q1 : 2*(o+g-a-R)-(o+2*g-n-a)-1≤2*Q) (b0 : b = 0) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g1 : 1≤g) (hM : m+4*c≤2*(o+2*g)) (ha : 0≤a) (hcQ : Q+j-1≤2*C) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i1 : i = 1) (mn : m = 2*n-b) (oj : o = 2*j+u) (u1 : u = 1) : False := by
  linarith only [P0, Q1, b0, c0, contra2, g1, hM, ha, hcQ, hk, hl, hr, i1, mn, oj, u1]

private theorem latticeLeaf122 {o g a h m k P Q C loss R c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (Q0 : o+g-a-R≤Q) (b0 : b = 0) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (hM : m+4*c≤2*(o+2*g)) (hcQ : Q+j-1≤2*C) (hd : o+2*g+1≤m) (he : a+h = 2*o+y) (hh : -i≤h) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (ho : -i≤o) (hr : o+2*g-m-i-a = 2*R) (i1 : i = 1) (mn : m = 2*n-b) (oj : o = 2*j+u) (u1 : u = 1) (y1 : y = 1) : False := by
  first | omega | grind

private theorem latticeLeaf123 {o g a h m k P C loss R c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (b0 : b = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g1 : 1≤g) (hM : m+4*c≤2*(o+2*g)) (hcP : P+j-1≤2*C) (hd : o+2*g+1≤m) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (ho : -i≤o) (hr : o+2*g-m-i-a = 2*R) (i1 : i = 1) (mn : m = 2*n-b) (oj : o = 2*j+u) (u1 : u = 1) (y1 : y = 1) : False := by
  first | omega | grind

private theorem latticeLeaf124 {o g a h m k P Q C loss R d c i y j n u b : ℤ} (Q0 : o+g-a-R≤Q) (b1 : b = 1) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (ha : 0≤a) (hcQ : Q+j-1≤2*C) (he : a+h = 2*o+y) (hg : 0≤g) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hp1 : j≤P) (hr : o+2*g-m-i-a = 2*R) (i1 : i = 1) (mn : m = 2*n-b) (oj : o = 2*j+u) (pb : 2*(d-i)+1≤h+2*d-i-m) (u1 : u = 1) (y0 : y = 0) : False := by
  linarith only [Q0, b1, c0, contra2, ha, hcQ, he, hg, hk, hl, hp1, hr, i1, mn, oj, pb, u1, y0]

private theorem latticeLeaf125 {o g a m k P Q C loss R c i j n u b : ℤ} (Q1 : 2*(o+g-a-R)-(o+2*g-n-a)-1≤2*Q) (b1 : b = 1) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g0 : g = 0) (hM : m+4*c≤2*(o+2*g)) (hcQ : Q+j-1≤2*C) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hp1 : j≤P) (hr : o+2*g-m-i-a = 2*R) (i1 : i = 1) (mn : m = 2*n-b) (oj : o = 2*j+u) (u1 : u = 1) : False := by
  linarith only [Q1, b1, c0, contra2, g0, hM, hcQ, hk, hl, hp1, hr, i1, mn, oj, u1]

private theorem latticeLeaf126 {o g a h m k P C loss R d c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (b1 : b = 1) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (hM : m+4*c≤2*(o+2*g)) (ha : 0≤a) (hcP : P+j-1≤2*C) (hd : o+2*g+1≤m) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i1 : i = 1) (mn : m = 2*n-b) (oj : o = 2*j+u) (pb : 2*(d-i)+1≤h+2*d-i-m) (u1 : u = 1) (y0 : y = 0) : False := by
  linarith only [P1, b1, c0, contra2, hM, ha, hcP, hd, he, hk, hl, hr, i1, mn, oj, pb, u1, y0]

private theorem latticeLeaf127 {o g a m k P Q C loss R c i j n u b : ℤ} (P0 : g-i-R≤P) (Q0 : o+g-a-R≤Q) (b1 : b = 1) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (hM : m+4*c≤2*(o+2*g)) (ha : 0≤a) (hcQ : Q+j-1≤2*C) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hp1 : j≤P) (hr : o+2*g-m-i-a = 2*R) (i1 : i = 1) (mn : m = 2*n-b) (oj : o = 2*j+u) (u1 : u = 1) : False := by
  linarith only [P0, Q0, b1, c0, contra2, hM, ha, hcQ, hk, hl, hp1, hr, i1, mn, oj, u1]

private theorem latticeLeaf128 {o g a m k P Q C loss R c i j n u b : ℤ} (P0 : g-i-R≤P) (Q1 : 2*(o+g-a-R)-(o+2*g-n-a)-1≤2*Q) (b1 : b = 1) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g1 : 1≤g) (hM : m+4*c≤2*(o+2*g)) (ha : 0≤a) (hcQ : Q+j-1≤2*C) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (hr : o+2*g-m-i-a = 2*R) (i1 : i = 1) (mn : m = 2*n-b) (oj : o = 2*j+u) (u1 : u = 1) : False := by
  linarith only [P0, Q1, b1, c0, contra2, g1, hM, ha, hcQ, hk, hl, hr, i1, mn, oj, u1]

private theorem latticeLeaf129 {o g a h m k P C loss R c i y j n u b : ℤ} (P1 : 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P) (b1 : b = 1) (c0 : c = 0) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (g1 : 1≤g) (hM : m+4*c≤2*(o+2*g)) (hcP : P+j-1≤2*C) (he : a+h = 2*o+y) (hk : 2*n-2*i+4*c≤k) (hl : loss≤2*m-(o+2*g)+2*i) (ho : -i≤o) (hr : o+2*g-m-i-a = 2*R) (i1 : i = 1) (mn : m = 2*n-b) (oj : o = 2*j+u) (u1 : u = 1) (y1 : y = 1) : False := by
  linarith only [P1, b1, c0, contra2, g1, hM, hcP, he, hk, hl, ho, hr, i1, mn, oj, u1, y1]

private theorem latticeRoute0 {o g a h m k P Q C loss R d c i y j n u b : ℤ} (z : LatticeRows6415 o g a h m k P Q C loss R d c i y j n u b) (contra1 : k+3*C+7*i-4*c+1≤loss) (d0 : d = 0) (i0 : i = 0) (c0 : c = 0) (u0 : u = 0) : False := by
  rcases z.cs3 with b0 | b1
  · rcases z.cs4 with y0 | y1
    · rcases z.cs5 with g0 | g1
      · rcases z.cs6 with P0 | P1
        · rcases z.cs7 with Q0 | Q1
          · exact latticeLeaf0 P0 Q0 b0 c0 contra1 g0 z.hM z.hcP z.hcQ z.hd z.hk z.hl z.hr i0 z.mn z.oj u0
          · exact latticeLeaf1 Q1 b0 c0 contra1 g0 z.hM z.hcQ z.hd z.hk z.hl z.hr i0 z.mn z.oj u0
        · exact latticeLeaf2 P1 b0 c0 contra1 g0 z.hM z.hcP z.hd z.he z.hk z.hl z.hr i0 z.mn z.oj u0 y0
      · rcases z.cs6 with P0 | P1
        · exact latticeLeaf3 P0 b0 c0 contra1 g1 z.hM z.ha z.hcP z.hk z.hl z.ho z.hr i0 z.mn z.oj u0
        · rcases z.cs7 with Q0 | Q1
          · exact latticeLeaf4 Q0 b0 c0 contra1 g1 z.hM z.hcQ z.he z.hh z.hk z.hl z.ho z.hr i0 z.mn z.oj u0 y0
          · exact latticeLeaf5 Q1 b0 c0 contra1 z.hM z.hcQ z.hd z.hk z.hl z.ho z.hr i0 z.mn z.oj u0
    · rcases z.cs5 with g0 | g1
      · rcases z.cs6 with P0 | P1
        · rcases z.cs7 with Q0 | Q1
          · exact latticeLeaf0 P0 Q0 b0 c0 contra1 g0 z.hM z.hcP z.hcQ z.hd z.hk z.hl z.hr i0 z.mn z.oj u0
          · exact latticeLeaf1 Q1 b0 c0 contra1 g0 z.hM z.hcQ z.hd z.hk z.hl z.hr i0 z.mn z.oj u0
        · exact latticeLeaf6 P1 b0 contra1 z.ha z.hcP z.hd z.he z.hg z.hk z.hl z.hr i0 z.mn z.oj (z.parB (Or.inl ⟨u0, y1⟩)) u0 y1
      · exact latticeLeaf7 b0 contra1 g1 z.ha z.hcP z.he z.hk z.hl z.hp z.hpy i0 z.mn z.oj (z.parB (Or.inl ⟨u0, y1⟩)) u0 y1
  · rcases z.cs4 with y0 | y1
    · rcases z.cs5 with g0 | g1
      · exact latticeLeaf8 b1 c0 contra1 g0 z.hM z.hcP z.hk z.hl z.hp z.hpy i0 z.mn z.oj u0 y0
      · rcases z.cs6 with P0 | P1
        · exact latticeLeaf9 P0 b1 c0 contra1 g1 z.hM z.ha z.hcP z.hk z.hl z.ho z.hr i0 z.mn z.oj u0
        · exact latticeLeaf10 P1 b1 contra1 g1 z.hcP z.he z.hk z.hl z.hm z.ho z.hr i0 z.mn z.oj u0 y0
    · exact latticeLeaf11 b1 c0 contra1 z.hM z.ha z.hcP z.he z.hk z.hl z.hp z.hpy i0 z.mn z.oj (z.parB (Or.inl ⟨u0, y1⟩)) u0 y1

private theorem latticeRoute1 {o g a h m k P Q C loss R d c i y j n u b : ℤ} (z : LatticeRows6415 o g a h m k P Q C loss R d c i y j n u b) (contra1 : k+3*C+7*i-4*c+1≤loss) (d0 : d = 0) (i0 : i = 0) (c0 : c = 0) (u1 : u = 1) : False := by
  rcases z.cs3 with b0 | b1
  · rcases z.cs4 with y0 | y1
    · exact latticeLeaf12 d0 z.hd z.he z.hg (z.parA (Or.inr ⟨u1, d0⟩)) (z.parB (Or.inr ⟨u1, y0⟩)) y0
    · rcases z.cs5 with g0 | g1
      · rcases z.cs6 with P0 | P1
        · exact latticeLeaf13 P0 b0 c0 contra1 d0 z.hM z.hcP z.hd z.hk z.hl z.hr i0 z.mn z.oj (z.parA (Or.inr ⟨u1, d0⟩)) u1
        · exact latticeLeaf14 P1 b0 c0 contra1 g0 z.hM z.hcP z.hd z.he z.hk z.hl z.hr i0 z.mn z.oj u1 y1
      · exact latticeLeaf15 b0 contra1 d0 g1 z.hcP z.he z.hh z.hk z.hl z.hp z.hpy i0 z.mn z.oj (z.parA (Or.inr ⟨u1, d0⟩)) u1 y1
  · exact latticeLeaf16 b1 c0 contra1 d0 z.hM z.hcP z.hd z.he z.hh z.hk z.hl z.hpy i0 z.mn z.oj (z.parA (Or.inr ⟨u1, d0⟩)) u1

private theorem latticeRoute2 {o g a h m k P Q C loss R d c i y j n u b : ℤ} (z : LatticeRows6415 o g a h m k P Q C loss R d c i y j n u b) (contra1 : k+3*C+7*i-4*c+1≤loss) (d0 : d = 0) (i0 : i = 0) (c1 : c = 1) (ac : a = 1) (hc : 2≤h) (oc : 1≤o) (u0 : u = 0) : False := by
  rcases z.cs3 with b0 | b1
  · rcases z.cs4 with y0 | y1
    · rcases z.cs5 with g0 | g1
      · exact latticeLeaf17 ac b0 c1 contra1 g0 z.hM hc z.hcP z.he z.hk z.hl z.hp1 i0 z.mn z.oj u0 y0
      · rcases z.cs6 with P0 | P1
        · exact latticeLeaf18 P0 ac b0 c1 contra1 z.hM hc z.hcP z.he z.hk z.hl z.hp1 z.hr i0 z.mn z.oj u0 y0
        · exact latticeLeaf19 P1 ac b0 c1 contra1 z.hM hc z.hcP z.he z.hk z.hl z.hp1 z.hr i0 z.mn z.oj u0 y0
    · exact latticeLeaf20 ac b0 c1 contra1 z.hM hc z.hcP z.he z.hk z.hl z.hpy i0 z.mn z.oj (z.parB (Or.inl ⟨u0, y1⟩)) u0
  · rcases z.cs4 with y0 | y1
    · rcases z.cs5 with g0 | g1
      · exact latticeLeaf21 ac b1 c1 contra1 g0 z.hM hc z.hcP z.he z.hk z.hl z.hp1 i0 z.mn z.oj u0 y0
      · rcases z.cs6 with P0 | P1
        · exact latticeLeaf22 P0 ac b1 c1 contra1 z.hM hc z.hcP z.he z.hk z.hl z.hpy z.hr i0 z.mn z.oj u0
        · exact latticeLeaf10 P1 b1 contra1 g1 z.hcP z.he z.hk z.hl z.hm z.ho z.hr i0 z.mn z.oj u0 y0
    · exact latticeLeaf23 ac b1 c1 contra1 z.hM hc z.hcP z.he z.hk z.hl z.hpy i0 z.mn z.oj (z.parB (Or.inl ⟨u0, y1⟩)) u0

private theorem latticeRoute3 {o g a h m k P Q C loss R d c i y j n u b : ℤ} (z : LatticeRows6415 o g a h m k P Q C loss R d c i y j n u b) (contra1 : k+3*C+7*i-4*c+1≤loss) (d1 : d = 1) (i0 : i = 0) (c0 : c = 0) (u0 : u = 0) : False := by
  rcases z.cs3 with b0 | b1
  · rcases z.cs4 with y0 | y1
    · rcases z.cs5 with g0 | g1
      · rcases z.cs6 with P0 | P1
        · exact latticeLeaf25 P0 b0 c0 contra1 d1 z.hM z.hcP z.hd z.hk z.hl z.hr i0 z.mn z.oj (z.parA (Or.inl ⟨u0, d1⟩)) u0
        · exact latticeLeaf2 P1 b0 c0 contra1 g0 z.hM z.hcP z.hd z.he z.hk z.hl z.hr i0 z.mn z.oj u0 y0
      · have bad := (z.source d1).2 g1
        omega
    · exact latticeLeaf26 b0 c0 contra1 d1 z.hM z.hcP z.hd z.he z.hk z.hl z.hpy i0 z.mn z.oj (z.parA (Or.inl ⟨u0, d1⟩)) (z.parB (Or.inl ⟨u0, y1⟩)) u0
  · exact latticeLeaf27 b1 c0 contra1 d1 z.hM z.hcP z.hd z.he z.hh z.hk z.hl z.hpy i0 z.mn z.oj (z.parA (Or.inl ⟨u0, d1⟩)) u0

private theorem latticeRoute4 {o g a h m k P Q C loss R d c i y j n u b : ℤ} (z : LatticeRows6415 o g a h m k P Q C loss R d c i y j n u b) (contra1 : k+3*C+7*i-4*c+1≤loss) (d1 : d = 1) (i0 : i = 0) (c0 : c = 0) (u1 : u = 1) : False := by
  rcases z.cs3 with b0 | b1
  · rcases z.cs4 with y0 | y1
    · rcases z.cs5 with g0 | g1
      · rcases z.cs6 with P0 | P1
        · rcases z.cs7 with Q0 | Q1
          · exact latticeLeaf28 Q0 b0 contra1 z.ha z.hcQ z.hd z.he z.hg z.hk z.hl z.hr i0 z.mn z.oj (z.parB (Or.inr ⟨u1, y0⟩)) u1 y0
          · exact latticeLeaf29 Q1 b0 contra1 z.ha z.hcQ z.hd z.he z.hg z.hk z.hl z.hr i0 z.mn z.oj (z.parB (Or.inr ⟨u1, y0⟩)) u1 y0
        · exact latticeLeaf30 P1 b0 contra1 z.ha z.hcP z.hd z.he z.hg z.hk z.hl z.hr i0 z.mn z.oj (z.parB (Or.inr ⟨u1, y0⟩)) u1 y0
      · have bad := (z.source d1).2 g1
        omega
    · rcases z.cs5 with g0 | g1
      · have bad := (z.source d1).1 g0
        omega
      · rcases z.cs6 with P0 | P1
        · rcases z.cs7 with Q0 | Q1
          · exact latticeLeaf31 P0 Q0 b0 c0 contra1 g1 z.hM z.hcP z.hcQ z.hk z.hl z.ho z.hr i0 z.mn z.oj u1
          · exact latticeLeaf32 Q1 b0 contra1 g1 z.hcQ z.hd z.hk z.hl z.ho z.hr i0 z.mn z.oj u1
        · rcases z.cs7 with Q0 | Q1
          · exact latticeLeaf33 P1 b0 contra1 g1 z.hcP z.hd z.he z.hk z.hl z.ho z.hr i0 z.mn z.oj u1 y1
          · exact latticeLeaf32 Q1 b0 contra1 g1 z.hcQ z.hd z.hk z.hl z.ho z.hr i0 z.mn z.oj u1
  · rcases z.cs4 with y0 | y1
    · exact latticeLeaf34 b1 contra1 z.ha z.hcP z.he z.hg z.hk z.hl z.hp z.hpy i0 z.mn z.oj (z.parB (Or.inr ⟨u1, y0⟩)) u1 y0
    · rcases z.cs5 with g0 | g1
      · have bad := (z.source d1).1 g0
        omega
      · rcases z.cs6 with P0 | P1
        · exact latticeLeaf35 P0 b1 c0 contra1 g1 z.hM z.ha z.hcP z.hk z.hl z.ho z.hr i0 z.mn z.oj u1
        · exact latticeLeaf36 P1 b1 c0 contra1 z.hM z.hcP z.hd z.he z.hk z.hl z.ho z.hr i0 z.mn z.oj u1 y1

private theorem latticeRoute5 {o g a h m k P Q C loss R d c i y j n u b : ℤ} (z : LatticeRows6415 o g a h m k P Q C loss R d c i y j n u b) (contra1 : k+3*C+7*i-4*c+1≤loss) (d1 : d = 1) (i0 : i = 0) (c1 : c = 1) (ac : a = 1) (hc : 2≤h) (oc : 1≤o) (u1 : u = 1) : False := by
  rcases z.cs3 with b0 | b1
  · rcases z.cs4 with y0 | y1
    · exact latticeLeaf38 ac b0 c1 contra1 z.hM z.hcP z.hd z.he z.hk z.hl z.hpy i0 z.mn z.oj (z.parB (Or.inr ⟨u1, y0⟩)) u1
    · rcases z.cs5 with g0 | g1
      · have bad := (z.source d1).1 g0
        omega
      · rcases z.cs6 with P0 | P1
        · exact latticeLeaf39 P0 ac b0 c1 contra1 z.hM z.hcP z.hd z.hk z.hl z.hr i0 z.mn z.oj u1
        · exact latticeLeaf33 P1 b0 contra1 g1 z.hcP z.hd z.he z.hk z.hl z.ho z.hr i0 z.mn z.oj u1 y1
  · rcases z.cs4 with y0 | y1
    · exact latticeLeaf34 b1 contra1 z.ha z.hcP z.he z.hg z.hk z.hl z.hp z.hpy i0 z.mn z.oj (z.parB (Or.inr ⟨u1, y0⟩)) u1 y0
    · rcases z.cs5 with g0 | g1
      · have bad := (z.source d1).1 g0
        omega
      · rcases z.cs6 with P0 | P1
        · exact latticeLeaf40 P0 ac b1 c1 contra1 z.hM hc z.hcP z.he z.hk z.hl z.hpy z.hr i0 z.mn z.oj u1
        · exact latticeLeaf41 P1 ac b1 c1 contra1 z.hM hc z.hcP z.he z.hk z.hl z.hpy z.hr i0 z.mn z.oj u1

private theorem latticeRoute6 {o g a h m k P Q C loss R d c i y j n u b : ℤ} (z : LatticeRows6415 o g a h m k P Q C loss R d c i y j n u b) (contra1 : k+3*C+7*i-4*c+1≤loss) (d1 : d = 1) (i1 : i = 1) (c0 : c = 0) (u0 : u = 0) : False := by
  rcases z.cs3 with b0 | b1
  · exact latticeLeaf42 b0 c0 contra1 d1 z.hM z.hcP z.he z.hh z.hk z.hl z.ho z.hp z.hpy i1 z.mn z.oj (z.parA (Or.inl ⟨u0, d1⟩)) u0
  · exact latticeLeaf43 b1 c0 contra1 d1 z.hM z.hcP z.he z.hh z.hk z.hl z.ho z.hp1 z.hpy i1 z.mn z.oj (z.parA (Or.inl ⟨u0, d1⟩)) u0

private theorem latticeRoute7 {o g a h m k P Q C loss R d c i y j n u b : ℤ} (z : LatticeRows6415 o g a h m k P Q C loss R d c i y j n u b) (contra1 : k+3*C+7*i-4*c+1≤loss) (d1 : d = 1) (i1 : i = 1) (c0 : c = 0) (u1 : u = 1) : False := by
  rcases z.cs3 with b0 | b1
  · rcases z.cs4 with y0 | y1
    · exact latticeLeaf44 b0 c0 contra1 z.hM z.ha z.hcP z.he z.hk z.hl z.hp z.hpy i1 z.mn z.oj (z.parB (Or.inr ⟨u1, y0⟩)) u1 y0
    · rcases z.cs5 with g0 | g1
      · have bad := (z.source d1).1 g0
        omega
      · rcases z.cs6 with P0 | P1
        · exact latticeLeaf45 P0 b0 c0 contra1 g1 z.hM z.ha z.hcP z.hk z.hl z.ho z.hr i1 z.mn z.oj u1
        · exact latticeLeaf46 P1 b0 contra1 g1 z.hcP z.he z.hk z.hl z.hm z.ho z.hr i1 z.mn z.oj u1 y1
  · rcases z.cs4 with y0 | y1
    · exact latticeLeaf47 b1 c0 contra1 z.hM z.ha z.hcP z.he z.hk z.hl z.hp z.hpy i1 z.mn z.oj (z.parB (Or.inr ⟨u1, y0⟩)) u1 y0
    · rcases z.cs5 with g0 | g1
      · have bad := (z.source d1).1 g0
        omega
      · rcases z.cs6 with P0 | P1
        · exact latticeLeaf48 P0 b1 c0 contra1 z.hM z.ha z.hcP z.hk z.hl z.ho z.hp z.hr i1 z.mn z.oj u1
        · exact latticeLeaf49 P1 b1 contra1 g1 z.hcP z.hd z.he z.hk z.hl z.ho z.hr i1 z.mn z.oj u1 y1

private theorem latticeRoute8 {o g a h m k P Q C loss R d c i y j n u b : ℤ} (z : LatticeRows6415 o g a h m k P Q C loss R d c i y j n u b) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (d0 : d = 0) (i0 : i = 0) (c0 : c = 0) (u0 : u = 0) : False := by
  rcases z.cs3 with b0 | b1
  · rcases z.cs4 with y0 | y1
    · rcases z.cs5 with g0 | g1
      · rcases z.cs6 with P0 | P1
        · rcases z.cs7 with Q0 | Q1
          · exact latticeLeaf51 P0 Q0 b0 c0 contra2 g0 z.hM z.hcQ z.hk z.hl z.hp1 z.hr i0 z.mn z.oj u0
          · exact latticeLeaf52 P0 Q1 b0 c0 contra2 z.hM z.ha z.hcQ z.hg z.hk z.hl z.hr i0 z.mn z.oj u0
        · exact latticeLeaf53 P1 b0 c0 contra2 g0 z.hM z.hcP z.hd z.he z.hk z.hl z.hr i0 z.mn z.oj u0 y0
      · rcases z.cs6 with P0 | P1
        · rcases z.cs7 with Q0 | Q1
          · exact latticeLeaf54 P0 Q0 b0 c0 contra2 g1 z.hM z.ha z.hcQ z.hk z.hl z.hr i0 z.mn z.oj u0
          · exact latticeLeaf55 P0 Q1 b0 c0 contra2 g1 z.hM z.ha z.hcQ z.hk z.hl z.hr i0 z.mn z.oj u0
        · rcases z.cs7 with Q0 | Q1
          · exact latticeLeaf56 P1 Q0 b0 c0 contra2 g1 z.hM z.hcQ z.he z.hh z.hk z.hl z.ho z.hr i0 z.mn z.oj u0 y0
          · exact latticeLeaf57 P1 b0 c0 contra2 z.hM z.hcP z.hd z.he z.hk z.hl z.ho z.hr i0 z.mn z.oj u0 y0
    · rcases z.cs5 with g0 | g1
      · rcases z.cs6 with P0 | P1
        · rcases z.cs7 with Q0 | Q1
          · exact latticeLeaf58 Q0 b0 c0 contra2 z.ha z.hcQ z.he z.hg z.hk z.hl z.hpy z.hr i0 z.mn z.oj (z.parB (Or.inl ⟨u0, y1⟩)) u0 y1
          · exact latticeLeaf59 Q1 b0 c0 contra2 z.ha z.hcQ z.he z.hg z.hk z.hl z.hpy z.hr i0 z.mn z.oj (z.parB (Or.inl ⟨u0, y1⟩)) u0 y1
        · exact latticeLeaf60 P1 b0 c0 contra2 g0 z.hM z.hcP z.hd z.he z.hk z.hl z.hr i0 z.mn z.oj u0 y1
      · rcases z.cs6 with P0 | P1
        · rcases z.cs7 with Q0 | Q1
          · exact latticeLeaf54 P0 Q0 b0 c0 contra2 g1 z.hM z.ha z.hcQ z.hk z.hl z.hr i0 z.mn z.oj u0
          · exact latticeLeaf52 P0 Q1 b0 c0 contra2 z.hM z.ha z.hcQ z.hg z.hk z.hl z.hr i0 z.mn z.oj u0
        · exact latticeLeaf61 P1 b0 c0 contra2 g1 z.ha z.hcP z.he z.hk z.hl z.hpy z.hr i0 z.mn z.oj (z.parB (Or.inl ⟨u0, y1⟩)) u0 y1
  · rcases z.cs4 with y0 | y1
    · rcases z.cs5 with g0 | g1
      · rcases z.cs6 with P0 | P1
        · rcases z.cs7 with Q0 | Q1
          · exact latticeLeaf62 P0 Q0 b1 c0 contra2 g0 z.hM z.hcQ z.hk z.hl z.hp1 z.hr i0 z.mn z.oj u0
          · exact latticeLeaf63 P0 Q1 b1 c0 contra2 z.hM z.ha z.hcQ z.hg z.hk z.hl z.hr i0 z.mn z.oj u0
        · exact latticeLeaf64 P1 b1 c0 contra2 g0 z.hM z.hcQ z.he z.hk z.hl z.hp1 z.hq1 z.hr i0 z.mn z.oj u0 y0
      · rcases z.cs6 with P0 | P1
        · rcases z.cs7 with Q0 | Q1
          · exact latticeLeaf65 P0 Q0 b1 c0 contra2 g1 z.hM z.ha z.hcQ z.hk z.hl z.hr i0 z.mn z.oj u0
          · exact latticeLeaf63 P0 Q1 b1 c0 contra2 z.hM z.ha z.hcQ z.hg z.hk z.hl z.hr i0 z.mn z.oj u0
        · exact latticeLeaf66 P1 b1 c0 contra2 z.hM z.ha z.hcP z.hcQ z.he z.hh z.hk z.hl z.hq1 z.hr i0 z.mn z.oj u0 y0
    · rcases z.cs5 with g0 | g1
      · rcases z.cs6 with P0 | P1
        · rcases z.cs7 with Q0 | Q1
          · exact latticeLeaf62 P0 Q0 b1 c0 contra2 g0 z.hM z.hcQ z.hk z.hl z.hp1 z.hr i0 z.mn z.oj u0
          · exact latticeLeaf63 P0 Q1 b1 c0 contra2 z.hM z.ha z.hcQ z.hg z.hk z.hl z.hr i0 z.mn z.oj u0
        · exact latticeLeaf67 P1 b1 c0 contra2 z.hM z.hcP z.hcQ z.he z.hk z.hl z.ho z.hq1 z.hr i0 z.mn z.oj u0 y1
      · rcases z.cs6 with P0 | P1
        · rcases z.cs7 with Q0 | Q1
          · exact latticeLeaf65 P0 Q0 b1 c0 contra2 g1 z.hM z.ha z.hcQ z.hk z.hl z.hr i0 z.mn z.oj u0
          · exact latticeLeaf63 P0 Q1 b1 c0 contra2 z.hM z.ha z.hcQ z.hg z.hk z.hl z.hr i0 z.mn z.oj u0
        · exact latticeLeaf67 P1 b1 c0 contra2 z.hM z.hcP z.hcQ z.he z.hk z.hl z.ho z.hq1 z.hr i0 z.mn z.oj u0 y1

private theorem latticeRoute9 {o g a h m k P Q C loss R d c i y j n u b : ℤ} (z : LatticeRows6415 o g a h m k P Q C loss R d c i y j n u b) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (d0 : d = 0) (i0 : i = 0) (c0 : c = 0) (u1 : u = 1) : False := by
  rcases z.cs3 with b0 | b1
  · rcases z.cs4 with y0 | y1
    · exact latticeLeaf12 d0 z.hd z.he z.hg (z.parA (Or.inr ⟨u1, d0⟩)) (z.parB (Or.inr ⟨u1, y0⟩)) y0
    · rcases z.cs5 with g0 | g1
      · rcases z.cs6 with P0 | P1
        · exact latticeLeaf68 P0 b0 c0 contra2 d0 z.hM z.hcP z.hd z.hg z.hk z.hl z.hr i0 z.mn z.oj (z.parA (Or.inr ⟨u1, d0⟩)) u1
        · exact latticeLeaf69 P1 b0 c0 contra2 g0 z.hM z.hcP z.hd z.he z.hk z.hl z.hr i0 z.mn z.oj u1 y1
      · rcases z.cs6 with P0 | P1
        · exact latticeLeaf68 P0 b0 c0 contra2 d0 z.hM z.hcP z.hd z.hg z.hk z.hl z.hr i0 z.mn z.oj (z.parA (Or.inr ⟨u1, d0⟩)) u1
        · exact latticeLeaf70 P1 b0 c0 contra2 d0 g1 z.hcP z.he z.hh z.hk z.hl z.ho z.hr i0 z.mn z.oj (z.parA (Or.inr ⟨u1, d0⟩)) u1 y1
  · rcases z.cs4 with y0 | y1
    · exact latticeLeaf12 d0 z.hd z.he z.hg (z.parA (Or.inr ⟨u1, d0⟩)) (z.parB (Or.inr ⟨u1, y0⟩)) y0
    · rcases z.cs5 with g0 | g1
      · rcases z.cs6 with P0 | P1
        · exact latticeLeaf71 P0 b1 c0 contra2 d0 z.hM z.hcP z.hd z.hg z.hk z.hl z.hr i0 z.mn z.oj (z.parA (Or.inr ⟨u1, d0⟩)) u1
        · exact latticeLeaf72 P1 b1 c0 contra2 g0 z.hM z.hcP z.he z.hk z.hl z.hpy z.hr i0 z.mn z.oj u1 y1
      · rcases z.cs6 with P0 | P1
        · exact latticeLeaf71 P0 b1 c0 contra2 d0 z.hM z.hcP z.hd z.hg z.hk z.hl z.hr i0 z.mn z.oj (z.parA (Or.inr ⟨u1, d0⟩)) u1
        · exact latticeLeaf73 P1 b1 c0 contra2 g1 z.hM z.hcP z.he z.hk z.hl z.ho z.hr i0 z.mn z.oj u1 y1

private theorem latticeRoute10 {o g a h m k P Q C loss R d c i y j n u b : ℤ} (z : LatticeRows6415 o g a h m k P Q C loss R d c i y j n u b) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (d0 : d = 0) (i0 : i = 0) (c1 : c = 1) (ac : a = 1) (hc : 2≤h) (oc : 1≤o) (u0 : u = 0) : False := by
  rcases z.cs3 with b0 | b1
  · rcases z.cs4 with y0 | y1
    · rcases z.cs5 with g0 | g1
      · rcases z.cs6 with P0 | P1
        · rcases z.cs7 with Q0 | Q1
          · exact latticeLeaf74 Q0 ac b0 c1 contra2 g0 z.hM z.hcQ z.hk z.hl z.hp1 z.hr i0 z.mn z.oj u0
          · exact latticeLeaf75 Q1 b0 c1 contra2 g0 z.hM z.hcQ z.hk z.hl z.hp1 z.hr i0 z.mn z.oj u0
        · exact latticeLeaf76 P1 ac b0 c1 contra2 z.hM hc z.hcP z.hd z.he z.hk z.hl z.hr i0 z.mn z.oj u0 y0
      · rcases z.cs6 with P0 | P1
        · rcases z.cs7 with Q0 | Q1
          · exact latticeLeaf77 P0 Q0 ac b0 c1 contra2 z.hM z.hcQ z.hg z.hk z.hl z.hr i0 z.mn z.oj u0
          · exact latticeLeaf78 P0 Q1 ac b0 c1 contra2 g1 z.hM z.hcQ z.hk z.hl z.hr i0 z.mn z.oj u0
        · exact latticeLeaf76 P1 ac b0 c1 contra2 z.hM hc z.hcP z.hd z.he z.hk z.hl z.hr i0 z.mn z.oj u0 y0
    · rcases z.cs5 with g0 | g1
      · rcases z.cs6 with P0 | P1
        · rcases z.cs7 with Q0 | Q1
          · exact latticeLeaf74 Q0 ac b0 c1 contra2 g0 z.hM z.hcQ z.hk z.hl z.hp1 z.hr i0 z.mn z.oj u0
          · exact latticeLeaf75 Q1 b0 c1 contra2 g0 z.hM z.hcQ z.hk z.hl z.hp1 z.hr i0 z.mn z.oj u0
        · exact latticeLeaf79 P1 b0 c1 contra2 g0 z.hM z.hcP z.hd z.he z.hk z.hl z.ho z.hr z.mn z.oj u0 y1
      · rcases z.cs6 with P0 | P1
        · rcases z.cs7 with Q0 | Q1
          · exact latticeLeaf77 P0 Q0 ac b0 c1 contra2 z.hM z.hcQ z.hg z.hk z.hl z.hr i0 z.mn z.oj u0
          · exact latticeLeaf78 P0 Q1 ac b0 c1 contra2 g1 z.hM z.hcQ z.hk z.hl z.hr i0 z.mn z.oj u0
        · exact latticeLeaf80 P1 ac b0 c1 contra2 z.hM hc z.hcP z.hd z.he z.hk z.hl z.hr i0 z.mn z.oj u0 y1
  · rcases z.cs4 with y0 | y1
    · rcases z.cs5 with g0 | g1
      · rcases z.cs6 with P0 | P1
        · rcases z.cs7 with Q0 | Q1
          · exact latticeLeaf81 Q0 ac b1 c1 contra2 g0 z.hM z.hcQ z.hk z.hl z.hp1 z.hr i0 z.mn z.oj u0
          · exact latticeLeaf82 Q1 b1 c1 contra2 g0 z.hM z.hcQ z.hk z.hl z.hp1 z.hr i0 z.mn z.oj u0
        · exact latticeLeaf83 P1 ac b1 c1 contra2 z.hM hc z.hcP z.hd z.he z.hk z.hl z.hr i0 z.mn z.oj u0 y0
      · rcases z.cs6 with P0 | P1
        · rcases z.cs7 with Q0 | Q1
          · exact latticeLeaf84 P0 Q0 ac b1 c1 contra2 g1 z.hM z.hcQ z.hk z.hl z.hr i0 z.mn z.oj u0
          · exact latticeLeaf85 P0 Q1 ac b1 c1 contra2 g1 z.hM z.hcQ z.hk z.hl z.hr i0 z.mn z.oj u0
        · exact latticeLeaf83 P1 ac b1 c1 contra2 z.hM hc z.hcP z.hd z.he z.hk z.hl z.hr i0 z.mn z.oj u0 y0
    · rcases z.cs5 with g0 | g1
      · rcases z.cs6 with P0 | P1
        · rcases z.cs7 with Q0 | Q1
          · exact latticeLeaf81 Q0 ac b1 c1 contra2 g0 z.hM z.hcQ z.hk z.hl z.hp1 z.hr i0 z.mn z.oj u0
          · exact latticeLeaf82 Q1 b1 c1 contra2 g0 z.hM z.hcQ z.hk z.hl z.hp1 z.hr i0 z.mn z.oj u0
        · exact latticeLeaf86 P1 ac b1 c1 contra2 z.hM hc z.hcP z.hd z.he z.hk z.hl z.hr i0 z.mn z.oj u0 y1
      · rcases z.cs6 with P0 | P1
        · rcases z.cs7 with Q0 | Q1
          · exact latticeLeaf84 P0 Q0 ac b1 c1 contra2 g1 z.hM z.hcQ z.hk z.hl z.hr i0 z.mn z.oj u0
          · exact latticeLeaf85 P0 Q1 ac b1 c1 contra2 g1 z.hM z.hcQ z.hk z.hl z.hr i0 z.mn z.oj u0
        · exact latticeLeaf86 P1 ac b1 c1 contra2 z.hM hc z.hcP z.hd z.he z.hk z.hl z.hr i0 z.mn z.oj u0 y1

private theorem latticeRoute11 {o g a h m k P Q C loss R d c i y j n u b : ℤ} (z : LatticeRows6415 o g a h m k P Q C loss R d c i y j n u b) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (d1 : d = 1) (i0 : i = 0) (c0 : c = 0) (u0 : u = 0) : False := by
  rcases z.cs3 with b0 | b1
  · rcases z.cs4 with y0 | y1
    · rcases z.cs5 with g0 | g1
      · rcases z.cs6 with P0 | P1
        · exact latticeLeaf87 P0 b0 contra2 d1 z.hM z.hcP z.hd z.hg z.hk z.hl z.ho z.hr i0 z.mn z.oj (z.parA (Or.inl ⟨u0, d1⟩)) u0
        · exact latticeLeaf53 P1 b0 c0 contra2 g0 z.hM z.hcP z.hd z.he z.hk z.hl z.hr i0 z.mn z.oj u0 y0
      · have bad := (z.source d1).2 g1
        omega
    · exact latticeLeaf88 d1 z.hd z.he z.hg (z.parA (Or.inl ⟨u0, d1⟩)) (z.parB (Or.inl ⟨u0, y1⟩)) y1
  · rcases z.cs4 with y0 | y1
    · rcases z.cs5 with g0 | g1
      · rcases z.cs6 with P0 | P1
        · exact latticeLeaf89 P0 b1 contra2 d1 z.hM z.hcP z.hd z.hg z.hk z.hl z.ho z.hr i0 z.mn z.oj (z.parA (Or.inl ⟨u0, d1⟩)) u0
        · exact latticeLeaf64 P1 b1 c0 contra2 g0 z.hM z.hcQ z.he z.hk z.hl z.hp1 z.hq1 z.hr i0 z.mn z.oj u0 y0
      · have bad := (z.source d1).2 g1
        omega
    · exact latticeLeaf88 d1 z.hd z.he z.hg (z.parA (Or.inl ⟨u0, d1⟩)) (z.parB (Or.inl ⟨u0, y1⟩)) y1

private theorem latticeRoute12 {o g a h m k P Q C loss R d c i y j n u b : ℤ} (z : LatticeRows6415 o g a h m k P Q C loss R d c i y j n u b) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (d1 : d = 1) (i0 : i = 0) (c0 : c = 0) (u1 : u = 1) : False := by
  rcases z.cs3 with b0 | b1
  · rcases z.cs4 with y0 | y1
    · rcases z.cs5 with g0 | g1
      · rcases z.cs6 with P0 | P1
        · rcases z.cs7 with Q0 | Q1
          · exact latticeLeaf90 Q0 b0 c0 contra2 z.ha z.hcQ z.he z.hg z.hk z.hl z.hp1 z.hr i0 z.mn z.oj (z.parB (Or.inr ⟨u1, y0⟩)) u1 y0
          · exact latticeLeaf91 Q1 b0 c0 contra2 z.ha z.hcQ z.he z.hg z.hk z.hl z.hpy z.hr i0 z.mn z.oj (z.parB (Or.inr ⟨u1, y0⟩)) u1 y0
        · exact latticeLeaf92 P1 b0 c0 contra2 z.ha z.hcQ z.hd z.he z.hg z.hk z.hl z.hq1 z.hr i0 z.mn z.oj (z.parB (Or.inr ⟨u1, y0⟩)) u1 y0
      · have bad := (z.source d1).2 g1
        omega
    · rcases z.cs5 with g0 | g1
      · have bad := (z.source d1).1 g0
        omega
      · rcases z.cs6 with P0 | P1
        · rcases z.cs7 with Q0 | Q1
          · exact latticeLeaf93 P0 Q0 b0 c0 contra2 g1 z.hM z.ha z.hcQ z.hk z.hl z.hr i0 z.mn z.oj u1
          · exact latticeLeaf94 P0 Q1 b0 c0 contra2 g1 z.hM z.ha z.hcQ z.hk z.hl z.hr i0 z.mn z.oj u1
        · rcases z.cs7 with Q0 | Q1
          · exact latticeLeaf95 P1 b0 c0 contra2 g1 z.hM z.hcP z.he z.hk z.hl z.ho z.hr i0 z.mn z.oj u1 y1
          · exact latticeLeaf95 P1 b0 c0 contra2 g1 z.hM z.hcP z.he z.hk z.hl z.ho z.hr i0 z.mn z.oj u1 y1
  · rcases z.cs4 with y0 | y1
    · rcases z.cs5 with g0 | g1
      · rcases z.cs6 with P0 | P1
        · rcases z.cs7 with Q0 | Q1
          · exact latticeLeaf96 P0 Q0 b1 c0 contra2 z.ha z.hcQ z.he z.hg z.hk z.hl z.hr i0 z.mn z.oj (z.parB (Or.inr ⟨u1, y0⟩)) u1 y0
          · exact latticeLeaf97 P0 Q1 b1 c0 contra2 z.ha z.hcQ z.he z.hg z.hk z.hl z.hr i0 z.mn z.oj (z.parB (Or.inr ⟨u1, y0⟩)) u1 y0
        · exact latticeLeaf98 P1 b1 c0 contra2 z.ha z.hcQ z.he z.hg z.hk z.hl z.hpy z.hq1 z.hr i0 z.mn z.oj (z.parB (Or.inr ⟨u1, y0⟩)) u1 y0
      · have bad := (z.source d1).2 g1
        omega
    · rcases z.cs5 with g0 | g1
      · have bad := (z.source d1).1 g0
        omega
      · rcases z.cs6 with P0 | P1
        · rcases z.cs7 with Q0 | Q1
          · exact latticeLeaf99 P0 Q0 b1 c0 contra2 g1 z.hM z.ha z.hcQ z.hk z.hl z.hr i0 z.mn z.oj u1
          · exact latticeLeaf100 P0 Q1 b1 c0 contra2 g1 z.hM z.ha z.hcQ z.hk z.hl z.hr i0 z.mn z.oj u1
        · exact latticeLeaf73 P1 b1 c0 contra2 g1 z.hM z.hcP z.he z.hk z.hl z.ho z.hr i0 z.mn z.oj u1 y1

private theorem latticeRoute13 {o g a h m k P Q C loss R d c i y j n u b : ℤ} (z : LatticeRows6415 o g a h m k P Q C loss R d c i y j n u b) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (d1 : d = 1) (i0 : i = 0) (c1 : c = 1) (ac : a = 1) (hc : 2≤h) (oc : 1≤o) (u1 : u = 1) : False := by
  rcases z.cs3 with b0 | b1
  · rcases z.cs4 with y0 | y1
    · rcases z.cs5 with g0 | g1
      · rcases z.cs6 with P0 | P1
        · rcases z.cs7 with Q0 | Q1
          · exact latticeLeaf101 Q0 ac b0 c1 contra2 g0 z.hM z.hcQ z.hk z.hl z.hpy z.hr i0 z.mn z.oj u1 y0
          · exact latticeLeaf102 Q1 b0 c1 contra2 g0 z.hM z.hcQ z.hk z.hl z.hpy z.hr i0 z.mn z.oj u1 y0
        · exact latticeLeaf103 P1 b0 c1 contra2 g0 z.hM z.hcQ z.he z.hk z.hl z.hpy z.hq1 z.hr i0 z.mn z.oj u1 y0
      · have bad := (z.source d1).2 g1
        omega
    · rcases z.cs5 with g0 | g1
      · have bad := (z.source d1).1 g0
        omega
      · rcases z.cs6 with P0 | P1
        · rcases z.cs7 with Q0 | Q1
          · exact latticeLeaf104 P0 Q0 ac b0 c1 contra2 g1 z.hM z.hcQ z.hk z.hl z.hr i0 z.mn z.oj u1
          · exact latticeLeaf105 P0 Q1 ac b0 c1 contra2 z.hM z.hcQ z.hk z.hl z.hpy z.hr i0 z.mn z.oj u1 y1
        · exact latticeLeaf106 P1 b0 c1 contra2 z.hM z.hcP z.he z.hk z.hl z.hpy z.hr i0 z.mn oc z.oj u1 y1
  · rcases z.cs4 with y0 | y1
    · rcases z.cs5 with g0 | g1
      · rcases z.cs6 with P0 | P1
        · rcases z.cs7 with Q0 | Q1
          · exact latticeLeaf107 Q0 ac b1 c1 contra2 g0 z.hM z.hcQ z.hk z.hl z.hpy z.hr i0 z.mn z.oj u1 y0
          · exact latticeLeaf108 Q1 b1 c1 contra2 g0 z.hM z.hcQ z.hk z.hl z.hpy z.hr i0 z.mn z.oj u1 y0
        · exact latticeLeaf109 P1 b1 c1 contra2 g0 z.hM z.hcQ z.he z.hk z.hl z.hpy z.hq1 z.hr i0 z.mn z.oj u1 y0
      · have bad := (z.source d1).2 g1
        omega
    · rcases z.cs5 with g0 | g1
      · have bad := (z.source d1).1 g0
        omega
      · rcases z.cs6 with P0 | P1
        · rcases z.cs7 with Q0 | Q1
          · exact latticeLeaf110 P0 Q0 ac b1 c1 contra2 z.hM z.hcQ z.hk z.hl z.hpy z.hr i0 z.mn z.oj u1 y1
          · exact latticeLeaf111 P0 Q1 ac b1 c1 contra2 g1 z.hM z.hcQ z.hk z.hl z.hr i0 z.mn z.oj u1
        · exact latticeLeaf112 P1 b1 c1 contra2 z.hM z.hcP z.he z.hk z.hl z.hpy z.hr i0 z.mn oc z.oj u1 y1

private theorem latticeRoute14 {o g a h m k P Q C loss R d c i y j n u b : ℤ} (z : LatticeRows6415 o g a h m k P Q C loss R d c i y j n u b) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (d1 : d = 1) (i1 : i = 1) (c0 : c = 0) (u0 : u = 0) : False := by
  rcases z.cs3 with b0 | b1
  · rcases z.cs4 with y0 | y1
    · rcases z.cs5 with g0 | g1
      · rcases z.cs6 with P0 | P1
        · exact latticeLeaf113 P0 b0 c0 contra2 d1 g0 z.hM z.hcP z.hk z.hl z.hp1 z.hr i1 z.mn z.oj (z.parA (Or.inl ⟨u0, d1⟩)) u0
        · exact latticeLeaf114 P1 b0 c0 contra2 g0 z.hM z.hcP z.he z.hk z.hl z.hp1 z.hr i1 z.mn z.oj u0 y0
      · have bad := (z.source d1).2 g1
        omega
    · exact latticeLeaf88 d1 z.hd z.he z.hg (z.parA (Or.inl ⟨u0, d1⟩)) (z.parB (Or.inl ⟨u0, y1⟩)) y1
  · rcases z.cs4 with y0 | y1
    · rcases z.cs5 with g0 | g1
      · rcases z.cs6 with P0 | P1
        · exact latticeLeaf115 P0 b1 contra2 d1 z.hM z.hcP z.hd z.hg z.hk z.hl z.ho z.hr i1 z.mn z.oj (z.parA (Or.inl ⟨u0, d1⟩)) u0
        · exact latticeLeaf116 P1 b1 c0 contra2 g0 z.hM z.hcP z.he z.hk z.hl z.hp1 z.hr i1 z.mn z.oj u0 y0
      · have bad := (z.source d1).2 g1
        omega
    · exact latticeLeaf88 d1 z.hd z.he z.hg (z.parA (Or.inl ⟨u0, d1⟩)) (z.parB (Or.inl ⟨u0, y1⟩)) y1

private theorem latticeRoute15 {o g a h m k P Q C loss R d c i y j n u b : ℤ} (z : LatticeRows6415 o g a h m k P Q C loss R d c i y j n u b) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) (d1 : d = 1) (i1 : i = 1) (c0 : c = 0) (u1 : u = 1) : False := by
  rcases z.cs3 with b0 | b1
  · rcases z.cs4 with y0 | y1
    · rcases z.cs5 with g0 | g1
      · rcases z.cs6 with P0 | P1
        · rcases z.cs7 with Q0 | Q1
          · exact latticeLeaf117 Q0 b0 c0 contra2 g0 z.hM z.hcQ z.he z.hk z.hl z.hpy z.hr i1 z.mn z.oj (z.parB (Or.inr ⟨u1, y0⟩)) u1 y0
          · exact latticeLeaf118 Q1 b0 c0 contra2 z.ha z.hcQ z.he z.hg z.hk z.hl z.hpy z.hr i1 z.mn z.oj (z.parB (Or.inr ⟨u1, y0⟩)) u1 y0
        · exact latticeLeaf119 P1 b0 c0 contra2 z.hM z.ha z.hcP z.hd z.he z.hk z.hl z.hr i1 z.mn z.oj (z.parB (Or.inr ⟨u1, y0⟩)) u1 y0
      · have bad := (z.source d1).2 g1
        omega
    · rcases z.cs5 with g0 | g1
      · have bad := (z.source d1).1 g0
        omega
      · rcases z.cs6 with P0 | P1
        · rcases z.cs7 with Q0 | Q1
          · exact latticeLeaf120 P0 Q0 b0 c0 contra2 g1 z.hM z.ha z.hcQ z.hk z.hl z.hr i1 z.mn z.oj u1
          · exact latticeLeaf121 P0 Q1 b0 c0 contra2 g1 z.hM z.ha z.hcQ z.hk z.hl z.hr i1 z.mn z.oj u1
        · rcases z.cs7 with Q0 | Q1
          · exact latticeLeaf122 P1 Q0 b0 c0 contra2 z.hM z.hcQ z.hd z.he z.hh z.hk z.hl z.ho z.hr i1 z.mn z.oj u1 y1
          · exact latticeLeaf123 P1 b0 contra2 g1 z.hM z.hcP z.hd z.he z.hk z.hl z.ho z.hr i1 z.mn z.oj u1 y1
  · rcases z.cs4 with y0 | y1
    · rcases z.cs5 with g0 | g1
      · rcases z.cs6 with P0 | P1
        · rcases z.cs7 with Q0 | Q1
          · exact latticeLeaf124 Q0 b1 c0 contra2 z.ha z.hcQ z.he z.hg z.hk z.hl z.hp1 z.hr i1 z.mn z.oj (z.parB (Or.inr ⟨u1, y0⟩)) u1 y0
          · exact latticeLeaf125 Q1 b1 c0 contra2 g0 z.hM z.hcQ z.hk z.hl z.hp1 z.hr i1 z.mn z.oj u1
        · exact latticeLeaf126 P1 b1 c0 contra2 z.hM z.ha z.hcP z.hd z.he z.hk z.hl z.hr i1 z.mn z.oj (z.parB (Or.inr ⟨u1, y0⟩)) u1 y0
      · have bad := (z.source d1).2 g1
        omega
    · rcases z.cs5 with g0 | g1
      · have bad := (z.source d1).1 g0
        omega
      · rcases z.cs6 with P0 | P1
        · rcases z.cs7 with Q0 | Q1
          · exact latticeLeaf127 P0 Q0 b1 c0 contra2 z.hM z.ha z.hcQ z.hk z.hl z.hp1 z.hr i1 z.mn z.oj u1
          · exact latticeLeaf128 P0 Q1 b1 c0 contra2 g1 z.hM z.ha z.hcQ z.hk z.hl z.hr i1 z.mn z.oj u1
        · exact latticeLeaf129 P1 b1 c0 contra2 g1 z.hM z.hcP z.he z.hk z.hl z.ho z.hr i1 z.mn z.oj u1 y1

private theorem latticeImpossible1 {o g a h m k P Q C loss R d c i y j n u b : ℤ} (z : LatticeRows6415 o g a h m k P Q C loss R d c i y j n u b) (contra1 : k+3*C+7*i-4*c+1≤loss) : False := by
  rcases z.cs0 with ⟨d0,i0⟩ | ⟨d1,i0⟩ | ⟨d1,i1⟩
  · rcases z.cs1 with c0 | ⟨c1,i0,ac,hc,oc⟩
    · rcases z.cs2 with u0 | u1
      · exact latticeRoute0 z contra1 d0 i0 c0 u0
      · exact latticeRoute1 z contra1 d0 i0 c0 u1
    · rcases z.cs2 with u0 | u1
      · exact latticeRoute2 z contra1 d0 i0 c1 ac hc oc u0
      · exact latticeLeaf24 ac c1 d0 z.hM z.hd i0 (z.parA (Or.inr ⟨u1, d0⟩))
  · rcases z.cs1 with c0 | ⟨c1,i0,ac,hc,oc⟩
    · rcases z.cs2 with u0 | u1
      · exact latticeRoute3 z contra1 d1 i0 c0 u0
      · exact latticeRoute4 z contra1 d1 i0 c0 u1
    · rcases z.cs2 with u0 | u1
      · exact latticeLeaf37 ac c1 d1 z.hM z.hd i0 (z.parA (Or.inl ⟨u0, d1⟩))
      · exact latticeRoute5 z contra1 d1 i0 c1 ac hc oc u1
  · rcases z.cs1 with c0 | ⟨c1,i0,ac,hc,oc⟩
    · rcases z.cs2 with u0 | u1
      · exact latticeRoute6 z contra1 d1 i1 c0 u0
      · exact latticeRoute7 z contra1 d1 i1 c0 u1
    · exact latticeLeaf50 i0 i1

private theorem latticeImpossible2 {o g a h m k P Q C loss R d c i y j n u b : ℤ} (z : LatticeRows6415 o g a h m k P Q C loss R d c i y j n u b) (contra2 : 5*k+4*P+3*C+23*i-24*c+1≤5*loss) : False := by
  rcases z.cs0 with ⟨d0,i0⟩ | ⟨d1,i0⟩ | ⟨d1,i1⟩
  · rcases z.cs1 with c0 | ⟨c1,i0,ac,hc,oc⟩
    · rcases z.cs2 with u0 | u1
      · exact latticeRoute8 z contra2 d0 i0 c0 u0
      · exact latticeRoute9 z contra2 d0 i0 c0 u1
    · rcases z.cs2 with u0 | u1
      · exact latticeRoute10 z contra2 d0 i0 c1 ac hc oc u0
      · exact latticeLeaf24 ac c1 d0 z.hM z.hd i0 (z.parA (Or.inr ⟨u1, d0⟩))
  · rcases z.cs1 with c0 | ⟨c1,i0,ac,hc,oc⟩
    · rcases z.cs2 with u0 | u1
      · exact latticeRoute11 z contra2 d1 i0 c0 u0
      · exact latticeRoute12 z contra2 d1 i0 c0 u1
    · rcases z.cs2 with u0 | u1
      · exact latticeLeaf37 ac c1 d1 z.hM z.hd i0 (z.parA (Or.inl ⟨u0, d1⟩))
      · exact latticeRoute13 z contra2 d1 i0 c1 ac hc oc u1
  · rcases z.cs1 with c0 | ⟨c1,i0,ac,hc,oc⟩
    · rcases z.cs2 with u0 | u1
      · exact latticeRoute14 z contra2 d1 i1 c0 u0
      · exact latticeRoute15 z contra2 d1 i1 c0 u1
    · exact latticeLeaf50 i0 i1

theorem alpha_first_lattice6415 (i o g a h y m k P Q C loss R d c : ℤ)
    (site : (d=0 ∧ i=0) ∨ (d=1 ∧ i=0) ∨ (d=1 ∧ i=1))
    (three : c=0 ∨ (c=1 ∧ i=0 ∧ a=1 ∧ 2≤h ∧ 1≤o))
    (orders : -i≤o ∧ 0≤g ∧ 0≤a ∧ -i≤h ∧ a+h=2*o+y ∧ 0≤y ∧ y≤1)
    (node : d=1 → y=(if 0<g then 1 else 0))
    (plane : 0≤m ∧ m≤2*(o+2*g) ∧ 2*((m+1)/2)-2*i+4*c≤k ∧ loss≤max 0 (2*m-(o+2*g))+2*i)
    (extra : o+2*g<m → m+4*c≤2*(o+2*g))
    (payers : 0≤P ∧ (o+y)/2≤P ∧ o/2≤P ∧ o/2≤Q ∧ o/2+(P-o/2)/2≤C ∧ o/2+(Q-o/2)/2≤C)
    (deep : o+2*g<m → o+2*g-m-i-a=2*R ∧
       g-i-R-(max 0 (o+2*g-(m+1)/2-h-i)+1)/2≤P ∧
       o+g-a-R-(max 0 (o+2*g-(m+1)/2-a)+1)/2≤Q ∧
       ((a+d-i-m)%2=1 → 1≤a+d-i-m) ∧
       ((h+2*d-i-m)%2=1 → 2*(d-i)+1≤h+2*d-i-m)) :
    loss≤k+3*C+7*i-4*c ∧ 5*loss≤5*k+4*P+3*C+23*i-24*c := by
  rcases orders with ⟨ho,hg,ha,hh,he,hy,hy'⟩
  rcases plane with ⟨hm,hM,hk,hu⟩
  rcases payers with ⟨hp,hpy,hp1,hq1,hcp,hcq⟩
  by_cases hd : o+2*g<m
  · obtain ⟨hr,hP,hQ,pa,pb⟩ := deep hd
    have ex := extra hd
    let j := o/2
    let n := (m+1)/2
    let u := o%2
    let b := 2*n-m
    have oj : o=2*j+u := by dsimp only [j,u]; omega
    have mn : m=2*n-b := by dsimp only [b]; ring
    have gu : g=0 ∨ 1≤g := by omega
    have pos : 0≤2*m-(o+2*g) := by omega
    rw [max_eq_right pos] at hu
    have parA (r : (u=0 ∧ d=1) ∨ (u=1 ∧ d=0)) : 1≤a+d-i-m := by
      apply pa
      clear * - r oj mn hr
      rcases r with r|r <;> omega
    have parB (r : (u=0 ∧ y=1) ∨ (u=1 ∧ y=0)) : 2*(d-i)+1≤h+2*d-i-m := by
      apply pb
      clear * - r oj mn hr he
      rcases r with r|r <;> omega
    have zp : g-i-R≤P ∨ 2*(g-i-R)-(o+2*g-n-h-i)-1≤2*P := by
      dsimp only [n]
      clear * - hP
      rcases le_total (o+2*g-(m+1)/2-h-i) 0 with hh|hh
      · rw [max_eq_left hh] at hP; left; omega
      · rw [max_eq_right hh] at hP; right; omega
    have zq : o+g-a-R≤Q ∨ 2*(o+g-a-R)-(o+2*g-n-a)-1≤2*Q := by
      dsimp only [n]
      clear * - hQ
      rcases le_total (o+2*g-(m+1)/2-a) 0 with hh|hh
      · rw [max_eq_left hh] at hQ; left; omega
      · rw [max_eq_right hh] at hQ; right; omega
    have zy : y=0 ∨ y=1 := by omega
    have zu : u=0 ∨ u=1 := by dsimp only [u]; omega
    have zb : b=0 ∨ b=1 := by dsimp only [b,n]; omega
    have yP : o+y-1≤2*P := by clear * - hpy; omega
    have cP : P+j-1≤2*C := by dsimp only [j]; clear * - hcp; omega
    have cQ : Q+j-1≤2*C := by dsimp only [j]; clear * - hcq; omega
    have nd (hd1 : d=1) : (g=0 → y=0) ∧ (1≤g → y=1) := by
      have nz := node hd1
      constructor
      · intro gz; simpa [gz] using nz
      · intro gp; simpa [show 0<g by omega] using nz
    have z : LatticeRows6415 o g a h m k P Q C loss R d c i y j n u b :=
      ⟨ho,hg,ha,hh,he,hm,ex,hk,hu,hp,yP,hp1,hq1,cP,cQ,hr,by omega,oj,mn,
        site,three,zu,zb,zy,gu,zp,zq,parA,parB,nd⟩
    constructor
    · by_contra! bad
      exact latticeImpossible1 z (by clear * - bad; omega)
    · by_contra! bad
      exact latticeImpossible2 z (by clear * - bad; omega)
  · clear extra deep node
    have hc : o/2≤C := by clear * - hcp hp1; omega
    have pay : loss≤k+4*i-4*c := by clear * - hd hm hu hk; omega
    have credit : c≤P := by
      rcases three with hz | ⟨hz,iz,az,h2,h1⟩
      · omega
      · clear * - hz az h2 h1 hpy he hy; omega
    have ci : -i≤C := by
      rcases site with ⟨_,hi⟩ | ⟨_,hi⟩ | ⟨_,hi⟩ <;> clear * - hi ho hc <;> omega
    constructor <;> linarith only [pay,ci,credit]


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
