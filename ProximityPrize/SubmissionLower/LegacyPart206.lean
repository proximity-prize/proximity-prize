-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart205

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open Koala73.Square
variable {F : Type*} [Field F] {m n E M b s d H k w : ℕ}
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable {w' A a p e : ℕ} {S t : Finset F} {U : F[X]} {g : F → F[X]}
def wire (k : ℕ) (A B : F[X]) : Bi :=
  A.map C + C ((Polynomial.X : F[X])^k)*B.map C
theorem wire_at (A B : F[X]) (z : F) :
    (wire k A B).map (evalRingHom z) = A+C (z^k)*B := by
  rw [wire,Polynomial.map_add,Polynomial.map_mul,fixed_desc,fixed_desc,map_C,
    coe_evalRingHom,eval_pow,eval_X]
theorem wire_size (A B : F[X]) : narrow (wire k A B) k := by
  have hA : narrow (A.map C) 0 := constant_height _
  have hB : narrow (B.map C) 0 := constant_height _
  have hp := narrow.const (H:=k) ((Polynomial.X : F[X])^k) (natDegree_X_pow k).le
  exact (hA.mono (Nat.zero_le _)).add (hp.mul hB)
theorem outside {D : F[X]} (h : ∀ x ∈ S, D.eval x ≠ 0) : IsCoprime D (nodes S) := by
  apply IsCoprime.prod_right
  intro x hx
  exact ((irreducible_X_sub_C x).coprime_iff_not_dvd.mpr
    (fun hd => h x hx (dvd_iff_isRoot.mp hd))).symm
def post (k : ℕ) (D V A B : F[X]) (w : F) : Post F :=
  ⟨D,wire k A B,wire k (C w*V) (-V)⟩
theorem post_works {D V A B : F[X]} {w : F} {W : F → F[X]}
    (hn : D ≠ 0) (hs : ∀ x ∈ S, D.eval x ≠ 0)
    (he : ∀ z, W z = A + C (z^k)*B)
    (hc : ∀ z ∈ t, IsCoprime D (W z))
    (hr : ∀ z ∈ t, D ∣ C (z^k-w)*V+W z*g z) :
    Works (post k D V A B w) k S t g := by
  refine ⟨hn,outside hs,wire_size A B,wire_size (C w*V) (-V),?_,?_⟩
  · intro z hz
    dsimp only [post]
    rw [wire_at,← he]
    exact hc z hz
  intro z hz
  dsimp only [post]
  rw [wire_at,wire_at,← he]
  apply (hr z hz).trans
  exact dvd_of_eq (by rw [map_sub];ring)
end Koala73.Polar
end
end
