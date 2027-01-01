import ProximityPrize.SubmissionLower.LedgerDeck19
import ProximityPrize.SubmissionLower.BrVault19
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 34000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 BoxTiny19 Koala73.Pivot7101
open Swell Swell.MarkMove18 Banner Plane Deck
open scoped Classical Pointwise


namespace Vault19
open SlideBounds19
variable {dep : ℕ}
variable {a b d e h i j k l m n p q r s u v w x y N U L W : ℕ} {z : Rule} {row : Lane18}

def Window (dep b u N r i j m n : ℕ) (z : Rule) : Prop :=
  Range b i j m n z (fun L h x s U => VaultPlan dep b u N L h x s U r)

def check (dep b u r i j m n p : ℕ) (row : Lane18) (z : Rule) (pack : Bundle) : Bool :=
  VaultLedger19.test dep pack.o row b u pack.v.a pack.v.w pack.v.l pack.v.e p &&
    pack.v.nEE9 b u i j m n r pack.o.cap z

theorem buy (h : Slide19.Info 2 1 u b u N p row) (pack : Bundle)
    (ht : check dep b u r i j m n p row z pack=true) : Window dep b u N r i j m n z := by
  intro L h₀ x s U hf hh hl hr hm hn hd hg
  obtain ⟨ok,h₁,h₂,he⟩ := h
  rw [check,nEH4,Bool.and_eq_true] at ht
  have hv := DeckRow.funded ht.2 hf hh hl hr hm hn hd hg
  exact ⟨p,row,ok,h₁,h₂,⟨_,_,_,_,_,_,_,_,ht.1,hv⟩,he.1,he.2.2⟩

theorem Window.joinL (h₁ : Window dep b u N r i k m n z) (h₂ : Window dep b u N r (k+1) j m n z) :
    Window dep b u N r i j m n z := by
  intro L h x s U hf hh hl hr hm hn hd hg
  by_cases h₀ : L≤k
  · exact h₁ L h x s U hf hh hl h₀ hm hn hd hg
  exact h₂ L h x s U hf hh (by omega) hr hm hn hd hg

theorem Window.joinN (h₁ : Window dep b u N r i j m k z) (h₂ : Window dep b u N r i j (k+1) n z) :
    Window dep b u N r i j m n z := by
  intro L h x s U hf hh hl hr hm hn hd hg
  by_cases h₀ : x≤k
  · exact h₁ L h x s U hf hh hl hr hm h₀ hd hg
  exact h₂ L h x s U hf hh hl hr (by omega) hn hd hg

def Stock (dep : ℕ) {k : Type} [Field k] (ρ : K →+* k) (fam : Family) (b u W L h s : ℕ) : Prop :=
  ∃ (r n : ℕ) (χ : I → ℕ), (∀ i, χ i ≤ r) ∧ Mark ρ fam χ n ∧
    VaultPlan dep b u W L h n s (∑ i, χ i) r

def Low (dep b u W i j : ℕ) : Prop :=
  ∀ (k E : Type) [Field k] [Field E] [Algebra (Polynomial k) E]
    [IsFractionRing (Polynomial k) E] [Infinite E] [CharP k 2130706433] [CharP E 2130706433]
    (ρ : K →+* k) (fam : Family) (F H : Form k) (h : ℕ) (μ : I → ℕ),
    Atom F H → Fits fam 132178 → H.totalDegree=b → Raw.index H=u → 
    (∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i)) →
    924 ≤ h → h ≤ 1107 → i ≤ altitude (131071+h) H → altitude (131071+h) H ≤ j →
    Stock dep ρ fam b u W (altitude (131071+h) H) h (∑ i, μ i)



theorem Low.glue (hl : Low dep b u W i L) (hr : Low dep b u W (L+1) j) : Low dep b u W i j := by
  intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hm hs ht hi hj
  by_cases he : altitude (131071+h) H ≤ L
  · exact hl k E ρ fam F H h μ ha fit hb hu hm hs ht hi he
  exact hr k E ρ fam F H h μ ha fit hb hu hm hs ht (by omega) hj

theorem naked (p : Window dep b u W 0 i j 0 0 ⟨1,0,0,262144*(b+u),0,0⟩) :
    Low dep b u W i j := by
  intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hm hs ht hi hj
  have hsum : ∑ r, μ r ≤ 262144*(b+u) := by
    calc
      _ ≤ ∑ _r : I, (b+u) := sum_le_sum fun r _ =>
        (contact_bound ha (hm r).divides).trans (by omega)
      _ = _ := by rw [sum_const,card_univ,IRSProfile.card_index,smul_eq_mul]
  refine ⟨0,0,fun _ => 0,fun _ => le_rfl,unmarked ρ fam,?_⟩
  apply p _ _ _ _ _ hs ht hi hj le_rfl le_rfl
  · rw [←hb]
    exact altitude_degree _ ha.prime.ne_zero
  simp [Rule.Holds,hsum]

def Item (dep b u q j : ℕ) : Prop :=
  ∀ {k E Φ : Type} [Field k] [IsAlgClosed k] [Field E] [Field Φ] [Algebra E Φ]
    [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E] [Infinite E]
    [CharP k 2130706433] [CharP E 2130706433] [CharP Φ 2130706433]
    {ρ : K →+* k} {fam : Family} {F H : Form k} {D : Polynomial k} {S : Axis k}
    {φ : MvPolynomial (Fin 4) E →ₐ[E] Φ} {δ : Derivation ℤ Φ Φ},
    let P := MvPolynomial.map (algebraMap (Polynomial k) E) H
    JetTrace18 ρ fam D S → Raw.Rich fam (fieldJet E ρ fam) F H (1000000000000*q) →
    (g : MidConcrete k fam (fieldJet E ρ fam)) → principal φ P → Fractions φ.toRingHom →
    Follows φ P g.d δ → H.totalDegree=b → Raw.index H=u → Fits fam 132178 →
    altitude (131071+D.natDegree) H ≤ j →
    ¬ Multiplicity φ δ 2 → ¬ Plane.Flux18.Safe φ δ (width P) → 3 ≤ P.degreeOf 3 → Brunn18.naq5 φ δ dep → False

theorem conclude (hu₁ : u≤17) (hb₁ : b≤42)
    (cost : j≤1100000000)
    (hcert : Low dep b u (1000000000000*q) (131995*b) j) : Item dep b u q j := by
  intro k E Φ _ _ _ _ _ _ _ _ _ _ _ ρ fam F H D S φ δ P τ hr g hφ hf hd hb hu fit hj _ hs hdeg hdep
  subst b u
  choose μ hh using fun i => precision_exists hr.toAtom (grid ρ i) (word ρ fam i)
  have hi := (Nat.mul_le_mul_right H.totalDegree
    (show 131995≤131071+D.natDegree by have := τ.floor;omega)).trans
    (altitude_degree _ hr.toAtom.prime.ne_zero)
  obtain ⟨r,n,χ,hχ,hmark,hp⟩ := hcert k E ρ fam F H D.natDegree μ hr.toAtom fit rfl rfl
    hh τ.floor τ.tight hi hj
  have ub : P.degreeOf 3 ≤ 5 := by
    refine degreeOf_le_iff.mpr fun x hx => ?_
    have hc : WeightCap Fin.val (Raw.index H) P := Finset.sup_le_iff.mp hr.full.index.le
    have h₀ : Contact.ord x ≤ Raw.index H := hc x hx
    rw [Contact.ord_eq] at h₀
    omega
  exact vault_solo τ hr g hφ hf hd hdeg ub hdep hb₁ (by have := hr.full.low;omega)
    hh hχ hmark hp cost hj

theorem Item.discharge (x : Item dep b u q j)
    (h : (u/3+u/3)*(dep-1)<b) : ResidualFrom 3 b u q j := by
  intro k E Φ _ _ _ _ _ _ _ _ _ _ _ ρ fam F H D S φ δ P τ hr g hφ hf hd hb hu fit hj hm hs hdeg
  refine x τ hr g hφ hf hd hb hu fit hj hm hs hdeg ?_
  have hn : φ (pderiv 3 P)≠0 := fun hv =>
    partial_out hr.full.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp hv))
  have hdg : P.degreeOf 3 ≤ u/3 := by
    refine degreeOf_le_iff.mpr fun a ha => ?_
    have hc : WeightCap Fin.val (Raw.index H) P := Finset.sup_le_iff.mp hr.full.index.le
    have h₀ : Contact.ord a ≤ Raw.index H := hc a ha
    rw [Contact.ord_eq] at h₀
    omega
  intro f _ i τ₀ F₀ h₀ h₁ h₂ h₃ h₄ h₅
  refine Brunn18.na9w (d:=dep) hφ hf hn hd (by omega : 0 < P.degreeOf 3) ?_ h₀ h₁ h₂ h₃ h₄ h₅
  change (P.degreeOf 3+P.degreeOf 3)*(dep-1)<P.totalDegree
  have he : P.totalDegree = b := hr.full.degree.trans hb
  rw [he]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add hdg hdg)) h

variable {f : Fare}
def audit (dep b u j : ℕ) (f : Fare) : ℕ → Strip → Bool
  | _, [] => false
  | i, t :: rest =>
    check dep b u 0 i t.1 0 0 f.p (f.wideRow 2 1 u b u) (revenue b u) t.2 &&
      if rest.isEmpty then decide (t.1=j) else audit dep b u j f (t.1+1) rest

theorem cover {xs : Strip} (h : f.wideOk 2 1 u b u N=true)
    (hx : audit dep b u j f i xs=true) :
    Window dep b u N 0 i j 0 0 (revenue b u) := by
  induction xs generalizing i with
  | nil => simp [audit] at hx
  | cons t rest ih =>
    rw [audit,Bool.and_eq_true] at hx
    have ht := buy (Fare.wideInfo h) t.2 hx.1
    split at hx
    · have he : t.1=j := of_decide_eq_true hx.2
      rwa [←he]
    exact ht.joinL (ih hx.2)

theorem low (f : Fare) (xs : Strip) (h : f.wideOk 2 1 u b u N=true)
    (hx : audit dep b u j f i xs=true) : Low dep b u N i j :=
  naked (cover h hx)


end Vault19
end Aster71.Contact
end

