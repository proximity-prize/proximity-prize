import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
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
attribute [local irreducible] Ndom
private noncomputable def support (u:G):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
local notation "∂" => rationalDerivative
/-- The order of the derivative pays the full local order at every even
place. Summing this bound rules out a nonzero derivative. -/
private theorem all_even53 {u:G} (un:u≠0) (ev:∀ x:L,ord x u%2=0) : ∂ u=0:=by
 by_contra bad
 let s:=support u∪support (∂ u)
 have h (v:G) (hc:support v⊆s):(∑ x∈s,ord x v)=spatialDegree v:=
  sum_ord_eq_intDegree v s (Finset.subset_union_left.trans hc) (Finset.subset_union_right.trans hc)
 have cmp:spatialDegree u ≤ spatialDegree (∂ u):=by
  rw [←h u Finset.subset_union_left,←h (∂ u) Finset.subset_union_right]
  apply Finset.sum_le_sum
  intro x _
  simpa only [ev x,sub_zero] using rational_derivative_lower_order x un bad
 have drop:=rational_derivative_spatial_degree_le u bad
 omega
def secondCap53 (flag:Bool) (n:ℤ):ℤ:=if flag then n/4 else 0
def secondPoint53 (flag:Bool) (R T w:ℤ):Prop:=
 if flag then ∃ u:ℤ,2*u=R-T ∧ T+u-u%2≤w else (R-T)%4=0
/-- Take a second derivative test on the quotient branch.  If the root
is flat, the test instead yields a congruence at every place. -/
theorem ratio53 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (Rn:R≠0) (Tn:T≠0)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (t:Route) (ev:A.P=0→t=.quotient→∀ x:L,(ord x (ext R)+ord x (ext T))%2=0):
  ∃ (flag:Bool) (w:G), w≠0 ∧
   spatialDegree w≤secondCap53 flag ((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T) ∧
   (A.P=0→t=.quotient→∀ x:L,secondPoint53 flag (ord x (ext R)) (ord x (ext T)) (ord x w)):=by
 by_cases pass:A.P=0 ∧ t=.quotient
 ·have rn:=(_root_.map_ne_zero ext).mpr Rn
  have tn:=(_root_.map_ne_zero ext).mpr Tn
  have flat:∂ (ext R*ext T)=0:=by
   apply all_even53 (mul_ne_zero rn tn)
   intro x
   rw [ord_mul x rn tn]
   exact ev pass.1 pass.2 x
  obtain ⟨U,ue⟩:=ratio_square_of_flat_product (ext R) (ext T) tn flat
  have un:U≠0:=fun z=>div_ne_zero rn tn (by rw [←ue,z,zero_pow (by decide)])
  have eo (x:L):ord x (ext R)-ord x (ext T)=2*ord x U:=by
   rw [←ord_div x rn tn,←ue,ord_pow x un]
   rfl
  by_cases du:∂ U=0
  ·refine ⟨false,1,one_ne_zero,?_,fun _ _ x=>?_⟩
   ·change spatialDegree (1:G)≤0
    exact le_of_eq (by simpa using spatialDegree_pow (one_ne_zero:(1:G)≠0) 0)
   ·change (ord x (ext R)-ord x (ext T))%4=0
    have u2:=flat_order un du x
    rw [eo]
    clear * - u2
    omega
  obtain ⟨td,rd⟩:=A.quartic_infinity Tn norm
  have tl:4*spatialDegree (ext T)≤NativeAlphaData.bound4 D s-2097152:=by
   rwa [spatialDegree_extend jK _ Tn]
  have rl:ext R+ext (planeMap A.nu)*ext T=0 ∨
    4*spatialDegree (ext R+ext (planeMap A.nu)*ext T)≤NativeAlphaData.bound4 D s-2097152:=by
   rw [←map_mul,←map_add]
   by_cases zero:R+planeMap A.nu*T=0
   ·left;rw [zero,map_zero]
   right
   rw [spatialDegree_extend jK _ zero]
   exact rd.resolve_left zero
  have hb:=square_degree39 (ext R) (ext T) (ext (planeMap A.nu)) U _ tn tl rl (nu_split39 A) ue.symm du
  rw [spatialDegree_extend jK _ Tn] at hb
  refine ⟨true,ext T*∂ U,mul_ne_zero tn du,?_,fun _ _ x=>?_⟩
  ·change _≤((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4
   clear * - hb
   omega
  ·change ∃ u:ℤ,2*u=ord x (ext R)-ord x (ext T) ∧ ord x (ext T)+u-u%2 ≤ ord x (ext T*∂ U)
   refine ⟨ord x U,(eo x).symm,?_⟩
   rw [ord_mul x tn du]
   have h:=rational_derivative_lower_order x un du
   clear * - h
   omega
 ·refine ⟨false,1,one_ne_zero,?_,fun he ht=> False.elim (pass ⟨he,ht⟩)⟩
  change spatialDegree (1:G)≤0
  exact le_of_eq (by simpa using spatialDegree_pow (one_ne_zero:(1:G)≠0) 0)
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
