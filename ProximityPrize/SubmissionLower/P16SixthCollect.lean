import ProximityPrize.SubmissionLower.P16SpireChange
import ProximityPrize.SubmissionLower.P16Arc026
import ProximityPrize.SubmissionLower.P16GlenNear

set_option linter.all false
set_option Elab.async false

section UnitSixthCollect
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire.Third
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Contact
open scoped Classical
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ} {L : ℕ}

theorem collectPeak [CharP k 2130706433] (hp : Prime H) (hl : 2 ≤ H.totalDegree)
    (hb : H.totalDegree < 2130706433)
    (hi : Function.Injective pin) (hn : Fintype.card ι=262144)
    (ht : ∀ i,lineX (pin i) ^ (μ i) ∣ tube (pin i) (msg i) H)
    (h : Comparison pin msg d) {j₀ : Slot}
    (hu : Raw.index H ≤ j₀.load) (hk : Peak j₀) (hj : pencil H j₀ ≠ 0) :
    ∃ s : Split ι,s.Valid H.totalDegree (Raw.index H) j₀.size d (altitude d H) μ := by
  obtain ⟨F₀,hf,hw,he,hm⟩ := Pine71.Spire.source d hu hk hj ht
  obtain ⟨M⟩ := layers_exist hf (by omega)
  refine ⟨_,data hb hp hl hi hn ht h hf hw he (fun i => ?_) M⟩
  have hc := compare hf (pin i) (msg i)
  have hc' := (hm i).2
  exact ⟨(hm i).1,by omega,by omega⟩

end Pine71.Spire.Third
end
end UnitSixthCollect

section UnitGladeOrigin
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Contact
open scoped Classical
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {j₀ z₀ : Slot}



theorem enough (s : Slot) (hu : s.load=6 ∨ s.load=7) : Broad s := by
  obtain ⟨a,b,c⟩ := s
  change a+2*b+3*c=6 ∨ a+2*b+3*c=7 at hu
  have hc : c≤2 := by omega
  interval_cases c
  · have hb : b≤3 := by omega
    interval_cases b
    · rcases hu with h|h
      · have : a=6 := by omega
        subst a;exact sixth66
      have : a=7 := by omega
      subst a;exact third77
    · rcases hu with h|h
      · have : a=4 := by omega
        subst a;exact sixth54
      have : a=5 := by omega
      subst a;exact third65
    · rcases hu with h|h
      · have : a=2 := by omega
        subst a;exact sixth42
      have : a=3 := by omega
      subst a;exact third53
    · rcases hu with h|h
      · have : a=0 := by omega
        subst a;exact Peak.broad (Or.inr (Or.inr (Or.inr rfl)))
      have : a=1 := by omega
      subst a;exact third41
  · have hb : b≤2 := by omega
    interval_cases b
    · rcases hu with h|h
      · have : a=3 := by omega
        subst a;exact sixth43
      have : a=4 := by omega
      subst a;exact third54
    · rcases hu with h|h
      · have : a=1 := by omega
        subst a;exact sixth31
      have : a=2 := by omega
      subst a;exact third42
    have : a=0 := by omega
    subst a;exact Peak.broad (Or.inr (Or.inr (Or.inl rfl)))
  have : b=0 := by omega
  subst b
  rcases hu with h|h
  · have : a=0 := by omega
    subst a;exact Peak.broad (Or.inl rfl)
  have : a=1 := by omega
  subst a;exact Peak.broad (Or.inr (Or.inl rfl))

theorem located {s : Slot} (hj : pencil F s ≠ 0) : ∃ x ∈ F.support,triplet x=s := by
  by_contra! h
  apply hj
  exact Finset.sum_eq_zero fun x hx => if_neg (h x hx)

def Station (F : Form k) (v : ℕ) :=
  ∃ s : Slot,s.load=Raw.index F ∧ s.size=v ∧ pencil F s ≠ 0 ∧
    (Peak s ∨ Ceiling F (Raw.index F) v)

theorem origin (hn : F≠0) : ∃ v,Station F v ∧ Ceiling F (Raw.index F) v ∧ v ≤ F.totalDegree := by
  let top := F.support.filter (fun x => ord x=Raw.index F)
  have ht : top.Nonempty := by
    obtain ⟨x,hx,he⟩ := F.support.exists_mem_eq_sup (support_nonempty.mpr hn) ord
    exact ⟨x,mem_filter.mpr ⟨hx,he.symm⟩⟩
  obtain ⟨x,hx,hmin⟩ := Finset.exists_min_image top (fun y => (triplet y).size) ht
  obtain ⟨hx',he⟩ := mem_filter.mp hx
  have hh : Ceiling F (Raw.index F) (triplet x).size := by
    intro s hs hp
    obtain ⟨y,hy,rfl⟩ := located hp
    exact hmin y (mem_filter.mpr ⟨hy,(triplet_load y).symm.trans hs⟩)
  refine ⟨_,⟨triplet x,(triplet_load x).trans he,rfl,pencil_ne hx',.inr hh⟩,hh,?_⟩
  have hm : x.degree ≤ F.totalDegree := Finset.le_sup (f:=fun y => y.degree) hx'
  have := triplet_degree x
  omega

end Pine71.Spire
end
end UnitGladeOrigin
