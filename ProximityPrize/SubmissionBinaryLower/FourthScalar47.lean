import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBetaNormal6407
import ProximityPrize.SubmissionBinaryLower.ExteriorLocator6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47

open Polynomial B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500

structure Caps (t l v D u T e : ℤ) : Prop where
  t0 : 0 ≤ t
  l0 : 0 ≤ l
  v0 : 0 ≤ v
  D0 : 0 ≤ D
  u0 : 0 ≤ u
  T0 : 0 ≤ T
  high : 3*v ≤ e
  short : 1000*t+1310*l ≤ 299825000+1195*v
  syz : D+2*(l+u)+T ≤ 2*t+4*l-4*v-5
  raw : e ≤ 3*t-2097156+2*(D+2*(l+u)+T)


/-- Here d,h,e,n,l,u,a,r count δ,K,E,M,L,U/L,a,R respectively. -/
structure Site (d h e n l u a r A B y s : ℤ) : Prop where
  d0 : 0 ≤ d
  d2 : d%2 = 0
  hk : d+2*u-2*l ≤ 2*h
  e0 : 0 ≤ e
  node : 0 ≤ n ∧ n ≤ 1
  low : 0 ≤ l
  off : 0 ≤ u
  disj : l+u ≤ n
  a0 : 0 ≤ a
  r0 : 0 ≤ r
  A0 : 0 ≤ A
  B0 : 0 ≤ B
  diff : d+2*(u+l)+a+h-1 ≤ 2*A
  value : 4*A = e+3*n+2*h-y
  common : 0<d → r≤1
  offR : 0<u → 0<d → r=0
  pole : 0<d → a<2*(d-r) → y=a+4*(r-d)
  out : u=1 → d=0 → a=0 → y=0
  odd : 0<d → r=1 → 1≤a
  even : 0<d → r=0 → a≠1
  op : 2*a-2+n-4*(n-u-l) ≤ e
  s0 : 0 ≤ s
  marked : n=1 → l=0 → 1≤a → 1≤s

variable {F : Type*} [Field F]
local notation "K" => BinaryIRSProfile.Field
noncomputable def mult (x : F) (p : F[X]) : ℤ := p.rootMultiplicity x

theorem mult_nonneg (x : F) (p : F[X]) : 0 ≤ mult x p := Int.natCast_nonneg _

theorem mult_ord (x : F) (p : F[X]) :
    mult x p = ord x (algebraMap F[X] (FractionRing F[X]) p) :=
  (ord_algebraMap x p).symm

theorem mult_mul (x : F) {p q : F[X]} (pn : p≠0) (qn : q≠0) :
    mult x (p*q) = mult x p + mult x q := by
  simp only [mult, rootMultiplicity_mul (mul_ne_zero pn qn), Nat.cast_add]

theorem mult_pow (x : F) {p : F[X]} (pn : p≠0) (k : ℕ) :
    mult x (p^k) = k * mult x p := by
  rw [mult_ord, map_pow, ord_pow x ((map_ne_zero_iff _ (IsFractionRing.injective F[X] (FractionRing F[X]))).mpr pn) k, ← mult_ord]

theorem mult_C (x c : F) : mult x (C c) = 0 := by
  simp [mult, rootMultiplicity_C]

theorem mult_triangle (x : F) {p q r : F[X]} (pn : p≠0) (qn : q≠0) (rn : r≠0)
    (eq : p=q+r) :
    min (mult x q) (mult x r) ≤ mult x p ∧
    (mult x q ≠ mult x r → mult x p = min (mult x q) (mult x r)) := by
  let f := algebraMap F[X] (FractionRing F[X])
  have nz (a : F[X]) (h : a≠0) : f a≠0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective F[X] (FractionRing F[X]))).mpr h
  have eg : f p=f q+f r := by rw [eq,map_add]
  rw [mult_ord,mult_ord,mult_ord]
  change min (ord x (f q)) (ord x (f r)) ≤ ord x (f p) ∧ _
  have lt := ord_triangle_of_add x (nz _ qn) (nz _ rn) (nz _ pn) eg.symm
  dsimp only [f] at lt ⊢
  omega

namespace Caps

variable {t l v D u T e : ℤ}

private theorem unpack (b : Caps t l v D u T e) :
    0≤t ∧ 0≤l ∧ 0≤v ∧ 0≤D ∧ 0≤u ∧ 0≤T ∧ 3*v≤e ∧
    1000*t+1310*l≤299825000+1195*v ∧ D+2*(l+u)+T≤2*t+4*l-4*v-5 ∧
    e≤3*t-2097156+2*(D+2*(l+u)+T) :=
  ⟨b.t0,b.l0,b.v0,b.D0,b.u0,b.T0,b.high,b.short,b.syz,b.raw⟩

theorem smallWr (b : Caps t l v D u T e)
    (_top : 2*T≤t+l) {g j p : ℤ}
    (dg : g≤t+l-2*T) (dj : j≤D+2*(l+u)+2*t-1048576)
    (dp : 2*p≤max (t+2*g+e) (2*t+2*l+2*j)) : p+2*e<D+2*u := by
  have := unpack b
  omega

theorem zeroG_large (b : Caps t l v D u T e) {a h : ℤ}
    (ad : a≤t) (ee : e≤2*a+t-2097156+2*(D+2*(l+u)+T))
    (hd : D+2*u≤h) (hh : 2*h≤a+e) :
    0<T ∧ t<a+2*T ∧ 3*2097152+2*t-5-T<2*a+4*1048575+4*T := by
  have := unpack b
  omega

theorem zeroG (b : Caps t l v D u T e) {a h k : ℤ}
    (ad : a≤t) (ee : e≤2*a+t-2097156+2*(D+2*(l+u)+T))
    (hd : D+2*u≤h) (hh : 2*h≤a+e)
    (kd : 2*k≤2*t-5-T) (ff : 2*a+4*1048575+4*T≤3*2097152+2*k) : False := by
  have := b.zeroG_large ad ee hd hh
  omega

theorem costs (b : Caps t l v D u T e)
    (top : 2*T≤t+l) {A B : ℤ}
    (da : 2*A≤D+2*(l+u)+2*t)
    (db : 2*B≤D+2*(l+u)+2*t-1048576) :
    t+e+4*B < 2*(D+2*u) ∧
    t+e+4*B < 4*(D+2*u-2*179966-2*(e+l)) ∧
    5*A < 6*D+12*u-4*(e+l) := by
  have := unpack b
  omega

end Caps

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47

