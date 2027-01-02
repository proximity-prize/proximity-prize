import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.O5
open Polynomial ubl lY Fl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2800000
set_option maxRecDepth 4900
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] jF
private noncomputable def support (u:G):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
local notation "∂" => rationalDerivative
private lemma lhm {u:G} (e:u≠0) (d:∀ x:L,ord x u%2=0): ∂ u=0:=by
 by_contra a
 let s:=support u∪support (∂ u)
 have h (v:G) (hc:support v⊆s):(∑ x∈s,ord x v)=jO v:=
  ujp v s (Finset.subset_union_left.trans hc) (Finset.subset_union_right.trans hc)
 have c:jO u ≤ jO (∂ u):=by
  rw[←h u Finset.subset_union_left,←h (∂ u) Finset.subset_union_right]
  apply Finset.sum_le_sum
  intro x _
  simpa only[d x,sub_zero] using ugV x e a
 have b:=ujh u a
 omega
def ehE (a:Bool) (n:ℤ):ℤ:=if a then n/4 else 0
def fvD (a:Bool) (R T w:ℤ):Prop:=
 if a then ∃ u:ℤ,2*u=R-T/\T+u-u%2≤w else (R-T)%4=0
lemma mje {D:kA} {s:pX D}
  {p q:K[X]} {R T:E} (A:CQ s p q R T)
  (m:R≠0) (e:T≠0)
  (norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (t:VG) (n:A.P=0->t=.quotient→∀ x:L,(ord x (ext R)+ord x (ext T))%2=0):
  ∃ (flag:Bool) (w:G),w≠0 ∧
   jO w≤ehE flag ((CQ.aea D s-2097152)/2+2*jO T) ∧
   (A.P=0->t=.quotient→∀ x:L,fvD flag (ord x (ext R)) (ord x (ext T)) (ord x w)):=by
 by_cases a:A.P=0/\t=.quotient
 ·have f:=(_root_.map_ne_zero ext).mpr m
  have b:=(_root_.map_ne_zero ext).mpr e
  have d:∂ (ext R*ext T)=0:=by
   apply lhm (mul_ne_zero f b)
   intro x
   rw[sC x f b]
   exact n a.1 a.2 x
  obtain⟨U,g⟩:=fuF (ext R) (ext T) b d
  have j:U≠0:=fun z=>div_ne_zero f b (by rw[←g,z,zero_pow (by decide)])
  have k (x:L):ord x (ext R)-ord x (ext T)=2*ord x U:=by
   rw[←Xq x f b,←g,tI x j]
   rfl
  by_cases c:∂ U=0
  ·refine⟨false,1,one_ne_zero,?_,fun _ _ x=>?_⟩
   ·change jO (1:G)≤0
    exact le_of_eq (by simpa using El (one_ne_zero:(1:G)≠0) 0)
   ·change (ord x (ext R)-ord x (ext T))%4=0
    have C:=aCB j c x
    rw[k]
    clear*-C
    omega
  obtain⟨H,v⟩:=A.u2l e norm
  have B:4*jO (ext T)≤CQ.aea D s-2097152:=by
   rwa [uec jK _ e]
  have y:ext R+ext (ji A.nu)*ext T=0 ∨
    4*jO (ext R+ext (ji A.nu)*ext T)≤CQ.aea D s-2097152:=by
   rw[←map_mul,←map_add]
   by_cases zero:R+ji A.nu*T=0
   ·left;rw[zero,map_zero]
   right
   rw[uec jK _ zero]
   exact v.resolve_left zero
  have l:=hSZ (ext R) (ext T) (ext (ji A.nu)) U _ b B y (dgO A) g.symm c
  rw[uec jK _ e] at l
  refine⟨true,ext T*∂ U,mul_ne_zero b c,?_,fun _ _ x=>?_⟩
  ·change _≤((CQ.aea D s-2097152)/2+2*jO T)/4
   clear*-l
   omega
  ·change ∃ u:ℤ,2*u=ord x (ext R)-ord x (ext T)/\ord x (ext T)+u-u%2≤ord x (ext T*∂ U)
   refine⟨ord x U,(k x).symm,?_⟩
   rw[sC x b c]
   have h:=ugV x j c
   clear*-h
   omega
 ·refine⟨false,1,one_ne_zero,?_,fun o r=> False.elim (a ⟨o,r⟩)⟩
  change jO (1:G)≤0
  exact le_of_eq (by simpa using El (one_ne_zero:(1:G)≠0) 0)
