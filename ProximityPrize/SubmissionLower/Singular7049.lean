import ProximityPrize.SubmissionLower.Slab7049
import ProximityPrize.SubmissionLower.Probe7049

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7049
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.MiddleBanks (WindowCert BankRow)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7000.Cascade26A
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open Koala7014.ReverseCheck
open Koala7024
open Koala7024.Contact
open scoped Classical BigOperators

noncomputable section

open Koala7014.CascadePair Koala7014.CascadePair.Surface Koala7039
open Koala7000.FloorBeforeFrob (IsResidualSurf)
variable {u del} {M : P1.ModelAt 35289 u del} {Γ : Finset K} {F : P1.FamilyAt T7000 M Γ}
  {A B C : Finset K} {W : WindowCert} {J : Marks} {f g : ℕ} {σ : Share}
  {prop : Poly4 → Prop} {b : Boundary} {xs : List Lot}

open Lift (roof Slab Regular)
open MvPolynomial
variable {d r i a k b₀ s lo hi : ℕ} {x : Class4} {p : Poly4}


lemma deg2 (p : Poly4) : (exactClass4 p).1.2.2.1 = p.degreeOf 2 := by
  rw [degreeOf_eq_sup]
  rfl

lemma deriv_small (hp : Irreducible p) (hx : HasCap4 p x) (j : Fin 4)
    (h0 : 0 < p.degreeOf j) (h1 : p.degreeOf j < p7000) :
    ¬p ∣ pderiv j p ∧ HasCap4 (pderiv j p) x := by
  constructor
  · have hn := pderiv_ne_zero_of_natCast_ne_zero j p
      (Koala7000.StaticDiff.natCast_ne_zero_baseField h0 h1)
    have hd := degreeOf_pderiv_le_sub_one j p
    rintro ⟨g,hg⟩
    have hg0 : g ≠ 0 := right_ne_zero_of_mul (hg ▸ hn : p*g ≠ 0)
    rw [hg, degreeOf_mul_eq hp.ne_zero hg0] at hd
    omega
  · intro m hm
    rw [mem_support_iff,coeff_pderiv] at hm
    have h := hx _ (mem_support_iff.mpr (left_ne_zero_of_mul hm))
    simp only [Support4Cap,Set.mem_ofPred_eq,Finsupp.add_apply] at h ⊢
    omega

def derivativeSet (A : Finset K) (J : Marks) (p : Poly4) (j : Fin 4) :=
  (locus A J p).filter fun γ => pderiv j p ∈ J γ

def regularSet (A : Finset K) (J : Marks) (p : Poly4) :=
  (locus A J p).filter fun γ => pderiv 2 p ∉ J γ ∧ pderiv 3 p ∉ J γ

lemma loci_cover (A : Finset K) (J : Marks) (p : Poly4) :
    (locus A J p).card ≤ (regularSet A J p).card +
      ((derivativeSet A J p 2).card + (derivativeSet A J p 3).card) := by
  have hh : locus A J p ⊆ regularSet A J p ∪ (derivativeSet A J p 2 ∪ derivativeSet A J p 3) := by
    intro γ hγ
    simp only [Finset.mem_union, regularSet, derivativeSet, Finset.mem_filter, hγ, true_and]
    tauto
  exact (Finset.card_le_card hh).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))

def Sharp (W : WindowCert) (f d r i s : ℕ) : Prop :=
  let x := roof d r i 800
  let R := tune W f
  Chamber4 x.1 ∧ i < p7000 ∧ R.guards x x = true ∧ 2 * fee (R.rates x x) x ≤ s

instance (W : WindowCert) (f d r i s : ℕ) : Decidable (Sharp W f d r i s) := by
  unfold Sharp
  dsimp only
  unfold Chamber4
  infer_instance

theorem derivative_bound (e : AllOrders unitShare (tune W f) A J)
    (hp : Irreducible p) (hc : leClass4 (exactClass4 p) x)
    (ch : Chamber4 x.1) (hg : (tune W f).guards x x = true)
    (j : Fin 4) (h0 : 0 < p.degreeOf j) (h1 : p.degreeOf j < p7000) :
    (derivativeSet A J p j).card ≤ fee ((tune W f).rates x x) x := by
  obtain ⟨hn,hcap⟩ := deriv_small hp (hasCap4_mono hc (hasCap4_exactClass4 p)) j h0 h1
  have hh := (e 1 le_rfl).simple hp hn ch ch hc hcap hg (B:=derivativeSet A J p j)
    ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
    (fun γ hγ => (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2)
    (fun γ hγ => (Finset.mem_filter.mp hγ).2)
  rw [unitShare_total] at hh
  exact (show (derivativeSet A J p j).card ≤ fee ((tune W f).rates x x) (exactClass4 p) by
    exact_mod_cast hh).trans (fee_mono (fun _ => le_rfl) hc)

theorem charge_one (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3509) (hA : A ⊆ Γ)
    (e : AllOrders unitShare (tune W f) A (kernels M F))
    (hp : Irreducible p) (he : 0 < (exactClass4 p).1.2.2.1) (hz : 0 < p.degreeOf 3)
    (hx : leClass4 (exactClass4 p) (roof d r i b₀)) (hb : b₀ ≤ 800)
    (hl : lo ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ hi)
    (hx' : Sharp W f d r i s) (hc : Slab lo hi d r i 1 b₀ k) :
    (locus A (kernels M F) p).card ≤ k+s := by
  let J := kernels M F
  rw [deg2] at he
  obtain ⟨ch,hi',hg,hfee⟩ := hx'
  have hu : leClass4 (exactClass4 p) (roof d r i 800) := ⟨hx.1,hx.2.trans hb⟩
  have h2 := derivative_bound e hp hu ch hg 2 he (by rw [← deg2]; exact hu.1.2.2.1.trans_lt hi')
  have h3 := derivative_bound e hp hu ch hg 3 hz (lt_of_le_of_lt hu.2 (by change 800 < p7000;decide))
  have hr : (regularSet A J p).card ≤ k := by
    apply hc (F:=F) hlo hhi hl hh hp (hasCap4_mono hx (hasCap4_exactClass4 p)) he hz hz
    · exact ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)).trans hA
    intro γ hγ
    obtain ⟨hb,hg⟩ := Finset.mem_filter.mp hγ
    exact ⟨(Finset.mem_filter.mp hb).2,hg⟩
  refine (loci_cover _ _ _).trans (Nat.add_le_add hr ?_)
  rw [two_mul] at hfee
  exact (Nat.add_le_add h2 h3).trans hfee


end
end Koala7049
