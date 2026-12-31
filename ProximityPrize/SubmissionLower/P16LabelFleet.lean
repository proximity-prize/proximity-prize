import ProximityPrize.SubmissionLower.P16Arc025
import ProximityPrize.SubmissionLower.DegreeBands

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 16000
noncomputable section

namespace Pine71.Banner
open Finset Module Swell Contact
open scoped Classical
variable {k E Φ : Type} [Field k] [Field E] [Field Φ] [Algebra E Φ]
  {i j n r t l a w d c : ℕ}
  {S S' : Submodule E (Polynomial Φ)} {A B : Submodule E Φ}

/-- A family beating the dimension bound for the label interval [lo,hi]. -/
def Escape (S : Submodule E (Polynomial Φ)) (A B : Submodule E Φ) (lo hi : ℕ) : Prop :=
  ∃ U V : Submodule E (Polynomial Φ), Module.Finite E U ∧ Module.Finite E A ∧
    U ≤ S ∧ U ≤ palette hi A ∧ V ≤ U ∧
    (∀ P ∈ U, P.degree < lo → P ∈ V) ∧ B ≤ A ∧
    finrank E V + (hi+1-lo)*(finrank E A - finrank E B) < finrank E U

theorem Escape.mono (h : Escape S A B i j) (hs : S ≤ S') : Escape S' A B i j := by
  obtain ⟨U,V,hU,hA,h,hs'⟩ := h
  exact ⟨U,V,hU,hA,h.trans hs,hs'⟩

namespace LabelFleet

theorem distribute {good : ℕ → ℕ → Prop} (h : Bands good i j c) :
    ∃ f : ℕ → ℕ, (∑ d ∈ Ico i j, f d) = c ∧
      ∀ d, i ≤ d → d < j → ∃ b, d ≤ b ∧ b < j ∧ good b (f d) := by
  induction h with
  | nil n => exact ⟨fun _ => 0,by simp,fun _ _ _ => by omega⟩
  | @cons lo b stop r cost hle hlt valid _ ih =>
    obtain ⟨f,hf,hh⟩ := ih
    let g d := if d ≤ b then r else f d
    refine ⟨g,?_,?_⟩
    · have hp : ∑ d ∈ Ico lo (b+1),g d=(b+1-lo)*r := by
        rw [sum_congr rfl (g:=fun _ => r) (fun d hd => ite_eq_left (Nat.le_of_lt_succ (mem_Ico.mp hd).2)),
          sum_const,Nat.card_Ico,smul_eq_mul]
      have ht : ∑ d ∈ Ico (b+1) stop,g d=cost := by
        refine Eq.trans (sum_congr rfl ?_) hf
        intro d hd
        exact ite_eq_right (Nat.not_le.mpr (mem_Ico.mp hd).1)
      rw [←sum_Ico_consecutive _ (show lo ≤ b+1 by omega) hlt,hp,ht]
    intro d hd hs
    by_cases hu : d ≤ b
    · exact ⟨b,hu,hlt,by simpa only [g,ite_eq_left hu] using valid⟩
    simpa only [g,ite_eq_right hu] using hh d (by omega) hs

def below (A : Submodule E Φ) (n : ℕ) : Submodule E (Polynomial Φ) :=
  if n=0 then ⊥ else palette (n-1) A

@[simp] theorem below_succ (A : Submodule E Φ) (n : ℕ) :
    below A (n+1) = palette n A := by simp [below]

theorem below_dim (A : Submodule E Φ) [Module.Finite E A] (n : ℕ) :
    finrank E (below A n) = n * finrank E A := by
  cases n with
  | zero => rw [below,ite_eq_left rfl,zero_mul]; exact Submodule.finrank_eq_zero.mpr rfl
  | succ n => rw [below_succ,palette_dim]

theorem below_step (A : Submodule E Φ) (n : ℕ) : below A n ≤ palette n A := by
  unfold below
  split
  · exact bot_le
  exact palette_mono (by omega) le_rfl

theorem lower_mem {P : Polynomial Φ} (hp : P ∈ palette i A) (hd : P.degree < i) :
    P ∈ below A i := by
  by_cases he : P=0
  · rw [he]; exact zero_mem _
  have hi := (Polynomial.natDegree_lt_iff_degree_lt he).mpr hd
  rw [below,ite_eq_right (by omega)]
  exact mem_palette.mpr ⟨by omega,(mem_palette.mp hp).2⟩

variable {frame : ℕ → Submodule E Φ} {fee : ℕ → ℕ}

theorem step {price : ℕ → ℕ}
    (h₀ : frame 0 = ⊥) (hc : Monotone frame)
    (hf : ∀ t, Module.Finite E (frame t))
    (hm : ∀ t ≤ w, finrank E (frame (t+1))=finrank E (frame t)+fee t)
    (hr : ∀ t ≤ w, price t ≤ r → ¬Escape S (frame (w+1)) (frame (t+1)) i i) :
    finrank E (S ⊓ below (frame (w+1)) (i+1) : Submodule E (Polynomial Φ)) ≤
      finrank E (S ⊓ below (frame (w+1)) i : Submodule E (Polynomial Φ)) + due w fee price r := by
  let A := frame (w+1)
  let V := S ⊓ below A i
  let U := S ⊓ palette i A
  have hA : Module.Finite E A := hf _
  have hU : Module.Finite E U := Submodule.finiteDimensional_of_le
      (inf_le_right : U ≤ palette i A)
  have hu : finrank E U ≤ finrank E V + finrank E A := by
    exact slice_cost (below_step A i) S inferInstance (by rw [palette_dim,below_dim,Nat.succ_mul])
  have hh (n : ℕ) (hn : n ≤ w+1) :
      finrank E U + finrank E (frame n) ≤
      finrank E V + finrank E A + ∑ t ∈ range n, if r < price t then fee t else 0 := by
    induction n with
    | zero => rw [h₀,Submodule.finrank_eq_zero.mpr rfl,sum_range_zero,add_zero,add_zero]; exact hu
    | succ n ih =>
      have hn' : n ≤ w := by omega
      rw [sum_range_succ]
      split
      · specialize ih (by omega)
        rw [hm n hn']
        omega
      rename_i hle
      have hs : frame (n+1) ≤ A := hc hn
      have hd := Submodule.finrank_mono hs
      by_contra! hx
      apply hr n hn' (by omega)
      refine ⟨U,V,hU,hA,inf_le_left,inf_le_right,inf_le_inf_left _ (below_step A i),?_,hs,?_⟩
      · intro P hP he
        exact ⟨hP.1,lower_mem hP.2 he⟩
      change finrank E V+(i+1-i)*(finrank E A-finrank E (frame (n+1))) < finrank E U
      rw [show i+1-i=1 by omega,one_mul]
      omega
  specialize hh (w+1) le_rfl
  rw [below_succ]
  change finrank E U ≤ finrank E V + due w fee price r
  change finrank E U + finrank E A ≤ finrank E V + finrank E A + due w fee price r at hh
  omega

theorem account {price : ℕ → ℕ → ℕ}
    (h₀ : frame 0 = ⊥) (hc : Monotone frame)
    (hf : ∀ t, Module.Finite E (frame t))
    (hm : ∀ t ≤ w, finrank E (frame (t+1))=finrank E (frame t)+fee t)
    (hr : ∀ i ≤ l, ∀ t ≤ w, price t i ≤ r → ¬Escape S (frame (w+1)) (frame (t+1)) i i)
    (hS : S ≤ palette l (frame (w+1))) :
    finrank E S ≤ ∑ i ∈ range (l+1), due w fee (fun t => price t i) r := by
  have hs (m : ℕ) (hm' : m ≤ l+1) :
      finrank E (S ⊓ below (frame (w+1)) m : Submodule E (Polynomial Φ)) ≤
        ∑ i ∈ range m, due w fee (fun t => price t i) r := by
    induction m with
    | zero =>
      rw [below,ite_eq_left rfl,inf_bot_eq,sum_range_zero]
      exact le_of_eq (Submodule.finrank_eq_zero.mpr rfl)
    | succ m ih =>
      rw [sum_range_succ]
      exact (step (price:=fun t => price t m) h₀ hc hf hm (hr m (by omega))).trans
        (Nat.add_le_add_right (ih (by omega)) _)
  specialize hs (l+1) le_rfl
  rwa [below_succ,inf_eq_left.mpr hS] at hs

theorem reflect_le (h : palette l A ≤ palette l B) : A ≤ B := by
  intro x hx
  have hP : Polynomial.C x ∈ palette l A := by
    refine mem_palette.mpr ⟨by simp,?_⟩
    intro m
    rw [Polynomial.coeff_C]
    split
    · exact hx
    · exact zero_mem _
  simpa using (mem_palette.mp (h hP)).2 0


open Biv
variable [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H : Form k} {V : Submodule k (Labels k)} {ρ : Labels k → Polynomial Φ}

theorem sieve [Module.Finite k V] {good : ℕ → ℕ → ℕ → Prop} {cost : ℕ → ℕ}
    {residual : ℕ}
    (hz : faithful H E ρ) (hv : V ≤ physically k l a w d n)
    (h₀ : palette l (frame 0)=⊥) (hc : Monotone (fun t => palette l (frame t)))
    (hf : ∀ t, Module.Finite E (frame t))
    (hm : ∀ t ≤ w, finrank E (palette l (frame (t+1)))=
      finrank E (palette l (frame t))+(l+1)*fee t)
    (hV : ∀ P ∈ V,ρ P ∈ palette l (frame (w+1)))
    (hg : ∑ t ∈ range (w+1), fee t * cost t ≤ (l+1)*c)
    (hpay : ∀ t ≤ w, Bands (good t) 0 (l+1) (cost t))
    (hstop : ∀ m, (∀ P ∈ layer V H l a w d n m, Polynomial.C H ∣ P) →
        finrank k (layer V H l a w d n m) ≤ residual)
    (hp : (l+1)*c+residual < finrank k V) :
    ∃ t ≤ w, ∃ j ≤ l, ∃ r, good t j r ∧ ∃ i ≤ j,
      Escape (fleet E ρ (layer V H l a w d n r)) (frame (w+1)) (frame (t+1)) i i := by
  by_contra! hx
  have hz' : frame 0=⊥ := eq_bot_iff.mpr (reflect_le (l:=l) (by rw [h₀]; exact bot_le))
  have hc' : Monotone frame := fun _ _ h => reflect_le (hc h)
  have hm' : ∀ t ≤ w, finrank E (frame (t+1))=finrank E (frame t)+fee t := by
    intro t ht
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos l)
    have h := hm t ht
    have := hf (t+1)
    have := hf t
    rw [palette_dim,palette_dim] at h
    rwa [mul_add]
  choose! price hsum hquote using fun t ht => distribute (hpay t ht)
  let m := ∑ i ∈ range (l+1), ∑ t ∈ range (w+1), price t i
  let bill (r : ℕ) := ∑ i ∈ range (l+1), due w fee (fun t => price t i) r
  let T r := fleet E ρ (layer V H l a w d n r)
  have := hf (w+1)
  have he (r : ℕ) : T r ≤ palette l (frame (w+1)) :=
    fleet_le (cap:=fun t => palette l (frame t)) hV H l a d n r
  have hfin (r : ℕ) : Module.Finite E (T r) := Submodule.finiteDimensional_of_le (he r)
  have hdim (r : ℕ) : finrank E (T r) ≤ bill r := by
    apply account (price:=price) hz' hc' hf hm' _ (he r)
    intro i hi t ht htr esc
    obtain ⟨j,hij,hj,hq⟩ := hquote t ht i (Nat.zero_le _) (Nat.lt_succ_of_le hi)
    exact hx t ht j (Nat.le_of_lt_succ hj) _ hq i hij (esc.mono (slower htr))
  have hend : T m=⊥ := by
    have := hfin m
    apply Submodule.finrank_eq_zero.mp
    apply Nat.eq_zero_of_le_zero
    apply (hdim m).trans
    apply le_of_eq
    refine sum_eq_zero (fun i hi => sum_eq_zero (fun t ht => ?_))
    have hle : price t i ≤ m :=
      (single_le_sum (f:=fun u => price u i) (fun _ _ => Nat.zero_le _) ht).trans
        (single_le_sum (f:=fun v => ∑ u ∈ range (w+1),price u v) (fun _ _ => Nat.zero_le _) hi)
    exact ite_eq_right (not_lt.mpr hle)
  have hres := hstop m (by
    intro P hP
    apply zero_factor hz
    have : ρ P ∈ T m := enters hP
    rwa [hend,Submodule.mem_bot] at this)
  have hlim : ∀ r < m, layerLimit E ρ (layer V H l a w d n r) (bill r) := by
    intro r _ t p h hi
    have := hfin r
    have hs : Submodule.span E (Set.range fun i => ρ (p i)) ≤ T r := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact enters (h i)
    have ht := Submodule.finrank_mono hs
    rw [finrank_span_eq_card hi,Fintype.card_fin] at ht
    exact ht.trans (hdim r)
  have hbill : ∑ r ∈ range m, bill r ≤ (l+1)*c := by
    unfold bill
    rw [sum_comm]
    apply le_trans (sum_le_sum (fun i _ => due_total w m fee (fun t => price t i)))
    rw [sum_comm]
    apply le_trans _ hg
    refine sum_le_sum (fun t ht => ?_)
    rw [←mul_sum,←Nat.Ico_zero_eq_range,hsum t (Nat.le_of_lt_succ (mem_range.mp ht))]
  have hb := layer_bill hz hlim
  rw [layer_start hv] at hb
  exact hp.not_ge (hb.trans (Nat.add_le_add hbill hres))

end LabelFleet
end Pine71.Banner
end

