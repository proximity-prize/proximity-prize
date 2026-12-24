-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart190

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 225000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {F : Type*} [Field F]
local notation "η" => algebraMap (Polynomial F) (FractionRing (Polynomial F))
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
local notation "π₁" => (mapRingHom η)
open Koala73.Square
variable {r H e g : ℕ} {P : Polynomial (Polynomial (Polynomial F))} {R S : Polynomial (Polynomial F)}
variable {m p d n E : ℕ} {q b : Polynomial (Polynomial (Polynomial F))} {s S : Finset F}
local notation "L₀" => FractionRing (Polynomial F)
local notation "τ" => algebraMap (Polynomial L₀) (FractionRing (Polynomial L₀))
variable {U : F[X]} {M A : ℕ} {f : F → F[X]}
def priceTag (M e g : ℕ) := 2*e*(2*M)+(4*M+1)*g
structure Instance (S : Finset F) (U : F[X]) (f : F → F[X])
    (s : Finset F) (A d : ℕ) : Prop where
  diff : Set.InjOn f ↑s
  deg : ∀ z ∈ s, (f z).natDegree ≤ d
  rich : ∀ z ∈ s, ∃ T ⊆ S, A ≤ T.card ∧ ∀ x ∈ T, (f z).eval x = U.eval x
structure Cap (F : Type*) [Field F] [Fintype F] (p M n E e : ℕ) : Prop where
  fac : M < p
  expr : M*(n+E)+M*E ≤ e
  characteristic : e < p
  large : e*(2*M) < Fintype.card F
def Rooted (q : Aj) (s : Finset F) (f : F → F[X]) :=
  ∀ z ∈ s, (specialize q z).eval (f z) = 0
def Top (q : Aj) (s : Finset F) (f : F → F[X]) (d : ℕ) :=
  ∀ z ∈ s, (cert q q.natDegree).map (evalRingHom z) ≠ 0 →
    ((specialize (fleck q) z).eval (f z)).natDegree ≤
    ((derivative (specialize q z)).eval (f z)).natDegree + d
variable [Fintype F] [CharP F p]
theorem bill (hc : Cap F p M n E e) (hn : S.card ≤ n) (hu : U.natDegree ≤ n)
    (ht : Instance S U f s A d) (hr : Rooted q s f)
    (he : q.natDegree = m) (hm : 0 < m) (hM : m ≤ M)
    (hx : ∀ i, (q.coeff i).natDegree ≤ E) (hz : ∀ i, narrow (q.coeff i) H)
    (hy : resultant q (derivative q) m m ≠ 0) (hb : resultant q (fleck q) m m ≠ 0)
    (hi : Top q s f d) : s.card*(A-d) ≤ priceTag M e (A-d)*H := by
  let P := board m S U q
  let v := fun z : F => (cert q m).map (evalRingHom z) = 0
  let a := s.filter v
  let b := s.filter fun z => ¬v z
  have ha : a.card ≤ (4*M+1)*H :=
    ((cert_narrow hz).few (cert_ne he hm hy hb) s).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hM) _))
  have hp : b.card*(A-d) ≤ 2*e*(2*M*H) := by
    by_cases hv : b.Nonempty
    · obtain ⟨z,hz'⟩ := hv
      have hz₀ : (cert q m).map (evalRingHom z) ≠ 0 := (mem_filter.mp hz').2
      obtain ⟨hdeg,hsep,_⟩ := spec_deg he hm hz₀
      have hP : P ≠ 0 := by
        have hw : specialize P z ≠ 0 := by
          rw [show P = board m S U q from rfl,read_board,← seed_eq]
          exact seed_ne (U:=U) hdeg hm (nodes_ne S) hsep
        exact fun h => hw (by rw [h,specialize,Polynomial.map_zero])
      have hPx (i : ℕ) : (P.coeff i).natDegree ≤ e :=
        (seed_deg (m:=m) (q:=q) (n:=n) (e:=E) (A:=Polynomial F) (l:=(nodes S).map C) (U:=U.map C)
          (natDegree_map_le.trans ((nodes_deg S).le.trans hn))
          (natDegree_map_le.trans hu) hx i).trans
           ((Nat.add_le_add (Nat.mul_le_mul_right (n+E) hM) (Nat.mul_le_mul_right E hM)).trans hc.expr)
      have hPz (i : ℕ) : narrow (P.coeff i) (2*M*H) :=
        ((Size.deg F).lift.lift.up
          (seed_height (m:=m) (H:=H) (q:=q) (Size.deg F) (constant_height (nodes S)) (constant_height U) hz)
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hM))) i
      obtain ⟨hd,hx',hz''⟩ := split_bounds hP hPx hPz
      have hww : P.primPart.natDegree ≤ 2*M := by
        rw [natDegree_primPart]
        exact (seed_width (m:=m) (q:=q) (l:=(nodes S).map C) (U:=U.map C)).trans (Nat.mul_le_mul_left 2 hM)
      apply total (isPrimitive_primPart P) hx' hz''
        ((Nat.mul_le_mul_left e hww).trans_lt hc.large)
      intro w hw
      obtain ⟨hw',hc'⟩ := mem_filter.mp hw
      obtain ⟨T,hT,hA,ht'⟩ := ht.rich w hw'
      obtain ⟨h₁,h₂⟩ := due (hM.trans_lt hc.fac) he hm hy
        (hd.trans_lt hc.characteristic) (show P = board m S U q from rfl) (z:=w) hc'
        hT ht' (hr w hw') (hi w hw' (by rwa [he]))
      exact ⟨h₁,Nat.sub_le_iff_le_add.mpr (hA.trans h₂)⟩
    simp [not_nonempty_iff_eq_empty.mp hv]
  have hcard : a.card+b.card = s.card := card_filter_add_card_filter_not ..
  rw [← hcard,add_mul,add_comm,priceTag,add_mul]
  exact Nat.add_le_add (by rwa [mul_assoc (2*e)]) (by
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ ha)
end Koala73.Polar
end
end
