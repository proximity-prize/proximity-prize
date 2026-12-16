import ProximityPrize.SubmissionLower.Rebate88
import ProximityPrize.SubmissionLower.Chord88
import ProximityPrize.SubmissionLower.Fraction88
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
namespace Koala6979.Proof07
noncomputable section
open Finset
open K1 (K)
open K1_13 (Shape InBox Geom embed)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Subcase2b (GenJets)
open Koala6978.Jet4.Subcase2bCore
open Part41
open Part19 (Messages6979)
open scoped Classical BigOperators
local instance:Fact (Nat.Prime K1.p):= ⟨Koala6978.Jet4.AlgGeo.k1_p_prime⟩
local instance:CharP Geom K1.p:=charP_of_injective_ringHom embed.injective K1.p
local instance:CharP (Polynomial Geom) K1.p:=
  charP_of_injective_ringHom (Polynomial.C_injective (R:=Geom)) K1.p
local instance:CharP GenericField K1.p:=
  charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p
local instance:Infinite GenericField:=
  Infinite.of_injective (algebraMap (Polynomial Geom) GenericField)
    (IsFractionRing.injective (Polynomial Geom) GenericField)

open Pass86
namespace Retained
variable {w:Word} {Γ:Finset K} {s:Scalar} {hm:Messages6979 w Γ s}
variable {D:Retained hm} {J:Columns} {W H:GenJets} {n:ℕ} {a:ℕ → GenJets}

open Part41.Slices88
open Solve12 (Budget88 rent88)


inductive Grid89
 | leaf
 | left (p:ℕ) (l r:Grid89)
 | next (p:ℕ) (l r:Grid89)

def midPay89 (a i b j:ℕ):Bool:=
  let z:Shape:=⟨a,i,0⟩
  let c:=320*Nat.min (dot floorV z) (dot tilted z)
  Nat.ble (direct ⟨b,j,0⟩ true) c &&
  Nat.ble (direct ⟨b,j,j/3⟩ false) c

def midCheck89 (a i b j:ℕ) : Grid89→Bool
 | .leaf => decide (b+5*j<335 ∨ 367<a+5*i ∨ 3*b < i) ||
     midPay89 a i (Nat.min b (367-5*i)) (Nat.min j ((367-a)/5))
 | .left p l r => midCheck89 a i p j l && midCheck89 (p+1) i b j r
 | .next p l r => midCheck89 a i b p l && midCheck89 a (p+1) b j r

theorem midApply89 {u:ℕ} (hu:320≤u) (src:D.Source86 J) (all:D.AllOpen88 J u)
    {f:GenJets} (hf:Irreducible f) (hp:(shape4 f).b<K1.p)
    (lo:335≤weight f) (hi:weight f<368)
    {a i b j:ℕ} {p:Grid89}
    (m1:a≤(shape4 f).b) (m2:i≤(shape4 f).j)
    (m3:(shape4 f).b≤b) (m4:(shape4 f).j≤j)
    (h:midCheck89 a i b j p=true):
    D.fee88 f≤dot floorV (shape4 f) ∧ D.fee88 f≤dot tilted (shape4 f):=by
  induction p generalizing a i b j with
  | left z l r il ir =>
    rw [midCheck89,Bool.and_eq_true] at h
    rcases le_or_gt (shape4 f).b z with hy|hy
    · exact il m1 m2 hy m4 h.1
    exact ir hy m2 m3 m4 h.2
  | next z l r il ir =>
    rw [midCheck89,Bool.and_eq_true] at h
    rcases le_or_gt (shape4 f).j z with hy|hy
    · exact il m1 m2 m3 hy h.1
    exact ir m1 hy m3 m4 h.2
  | leaf =>
    have esc:=all f hf hp lo
    obtain ⟨w1,w2⟩:=index_range f
    change 335≤(shape4 f).b+5*(shape4 f).j at lo
    change (shape4 f).b+5*(shape4 f).j<368 at hi
    let B:=min b (367-5*i)
    let L:=min j ((367-a)/5)
    rw [midCheck89,Bool.or_eq_true] at h
    rcases h with h|h
    · have h':=of_decide_eq_true h
      omega
    rw [midPay89,Bool.and_eq_true] at h
    have e:320*D.fee88 f ≤ 320*Nat.min (dot floorV ⟨a,i,0⟩) (dot tilted ⟨a,i,0⟩):=by
      have c:320*D.fee88 f ≤ 1920*u*mass D.data D.T f:=by
        unfold fee88
        rw [←mul_assoc,mul_comm 320]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)
      by_cases hz:(shape4 f).t=0
      · have d:=direct86 src hf hp esc (x:=⟨B,L,0⟩) (by simp only [InBox,B,L];omega)
        rw [decide_eq_true hz] at d
        exact c.trans (d.trans (Nat.ble_eq.mp h.1))
      have d:=direct86 src hf hp esc (x:=⟨B,L,L/3⟩) (by simp only [InBox,B,L];omega)
      rw [decide_eq_false hz] at d
      exact c.trans (d.trans (Nat.ble_eq.mp h.2))
    have fin:=Nat.le_of_mul_le_mul_left e (by decide)
    rw [Nat.min_eq_min] at fin
    have proceed (x:Shape):dot x ⟨a,i,0⟩ ≤ dot x (shape4 f):=
      dot_mono86 ⟨le_rfl,le_rfl,le_rfl⟩ ⟨m1,m2,Nat.zero_le _⟩
    exact ⟨(fin.trans (min_le_left _ _)).trans (proceed _),(fin.trans (min_le_right _ _)).trans (proceed _)⟩

def grid89:Grid89:=(.left 183 (.next 36 (.left 91 (.leaf) (.next 18 (.leaf) (.left 137 (.leaf) (.next 27 (.leaf) (.left 160 (.leaf) (.next 32 (.leaf) (.leaf))))))) (.left 91 (.next 55 (.left 45 (.leaf) (.next 46 (.leaf) (.left 68 (.leaf) (.next 51 (.leaf) (.left 80 (.leaf) (.leaf)))))) (.left 45 (.next 64 (.left 22 (.leaf) (.next 60 (.leaf) (.leaf))) (.left 22 (.next 69 (.left 11 (.leaf) (.next 67 (.leaf) (.leaf))) (.leaf)) (.leaf))) (.next 64 (.left 68 (.next 60 (.leaf) (.leaf)) (.next 60 (.left 80 (.leaf) (.leaf)) (.leaf))) (.leaf)))) (.next 55 (.left 137 (.next 46 (.left 114 (.next 41 (.leaf) (.leaf)) (.next 41 (.leaf) (.left 126 (.leaf) (.next 44 (.leaf) (.leaf))))) (.left 114 (.next 51 (.left 103 (.next 49 (.leaf) (.leaf)) (.next 49 (.leaf) (.left 109 (.leaf) (.next 50 (.leaf) (.leaf))))) (.left 103 (.next 53 (.leaf) (.leaf)) (.leaf))) (.next 51 (.left 126 (.next 49 (.left 120 (.leaf) (.next 48 (.left 123 (.leaf) (.leaf)) (.leaf))) (.leaf)) (.next 49 (.left 132 (.next 48 (.left 129 (.next 47 (.leaf) (.leaf)) (.leaf)) (.leaf)) (.leaf)) (.leaf))) (.leaf)))) (.next 46 (.left 160 (.next 41 (.leaf) (.left 149 (.next 44 (.leaf) (.leaf)) (.leaf))) (.next 41 (.left 172 (.leaf) (.leaf)) (.leaf))) (.leaf))) (.leaf)))) (.next 36 (.left 275 (.next 18 (.leaf) (.left 229 (.next 27 (.leaf) (.left 206 (.next 32 (.leaf) (.leaf)) (.leaf))) (.leaf))) (.leaf)) (.leaf)))

set_option maxHeartbeats 14000000 in
theorem grid_ok89 : midCheck89 0 0 367 73 grid89=true:=by decide +kernel
end Retained
end
end Koala6979.Proof07
