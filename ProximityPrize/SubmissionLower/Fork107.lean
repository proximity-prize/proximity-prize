import ProximityPrize.SubmissionLower.Linear107
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Contact Banner Tests Bevel Contact.Triple Contact.Triple.LineEight
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H F G : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}
  {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {a b c d e f g h i j l m n p q r s t u v w : ℕ} {α β : k}
local notation "jets" => fieldJet E ρ fam
local notation "pd" => MvPolynomial.pderiv
namespace Tens
/- The degree-13 case has an exceptional leading term Y₀^10 Y₁ Y₂ Y₃.
The order-nine operator gives a quartic in Y₀ and the same coefficients at
order twelve give its third derivative. At precision ten their local orders
are at least three and one. The combinations inv and disc are constant in
Y₀ and have local orders at least three and four. If both vanish, an
identity for last forces its order to be even at each agreement site. -/
namespace Quart
section
section
variable {W : Type*} [CommRing W]
def inv (a b c d e : W) := a^3*e - 4*a^2*b*d + 6*a*b^2*c - 3*b^4
def aux (a b c d : W) := a^2*d - 3*a*b*c + 2*b^3
def disc (a b c d e : W) :=
  3*a^2*d^2 - 2*a*b*c*d + 3*b^2*c^2 - 4*b^3*d + 4*a*b^2*e - 4*a^2*c*e
def last (a b d e : W) := 2*b*d-a*e

theorem disc_eq (a b c d e : W) :
    a^2*disc a b c d e = 3*aux a b c d ^2 + 4*(b^2-a*c)*inv a b c d e := by
  unfold inv aux disc
  ring

theorem last_eq (a b c d e : W) :
    b^4 = a^2*last a b d e + inv a b c d e + 2*b*aux a b c d := by
  unfold inv last aux
  ring

theorem inv_div {a b c d e t : W} (hb : t∣b) (hc : t∣c) (hd : t^2∣d) (he : t^3∣e) :
    t^3 ∣ inv a b c d e := by
  obtain ⟨b,rfl⟩ := hb
  obtain ⟨c,rfl⟩ := hc
  obtain ⟨d,rfl⟩ := hd
  obtain ⟨e,rfl⟩ := he
  refine ⟨a^3*e - 4*a^2*b*d + 6*a*b^2*c - 3*t*b^4, ?_⟩
  unfold inv; ring

theorem disc_div {a b c d e t : W} (hb : t∣b) (hc : t∣c) (hd : t^2∣d) (he : t^3∣e) :
    t^4 ∣ disc a b c d e := by
  obtain ⟨b,rfl⟩ := hb
  obtain ⟨c,rfl⟩ := hc
  obtain ⟨d,rfl⟩ := hd
  obtain ⟨e,rfl⟩ := he
  refine ⟨3*a^2*d^2 - 2*a*b*c*d + 3*b^2*c^2 - 4*t*b^3*d + 4*a*t*b^2*e - 4*a^2*c*e, ?_⟩
  unfold disc; ring
end

variable {A B C₁ D₁ E₁ : Form k}

theorem inv_static (ha : pd 0 A=0) (hb : pd 0 B=A) (hc : pd 0 C₁=2*B)
    (hd : pd 0 D₁=3*C₁) (he : pd 0 E₁=4*D₁) : pd 0 (inv A B C₁ D₁ E₁)=0 := by
  simp only [inv,map_sub,map_add,pderiv_mul,pderiv_pow,map_ofNat,ha,hb,hc,hd,he,
    show pd 0 (3:Form k)=0 from pd_nat 0 3,show pd 0 (4:Form k)=0 from pd_nat 0 4,
    show pd 0 (6:Form k)=0 from pd_nat 0 6]
  norm_num
  ring

theorem disc_static (ha : pd 0 A=0) (hb : pd 0 B=A) (hc : pd 0 C₁=2*B)
    (hd : pd 0 D₁=3*C₁) (he : pd 0 E₁=4*D₁) : pd 0 (disc A B C₁ D₁ E₁)=0 := by
  simp only [disc,map_sub,map_add,pderiv_mul,pderiv_pow,ha,hb,hc,hd,he,
    show pd 0 (2:Form k)=0 from pd_nat 0 2,show pd 0 (3:Form k)=0 from pd_nat 0 3,
    show pd 0 (4:Form k)=0 from pd_nat 0 4]
  norm_num
  ring

theorem even_order {A B C : Polynomial k} (hb : B≠0) (he : B^4=A^2*C)
    (h : localX α^(2*m-1) ∣ C) : localX α^(2*m) ∣ C := by
  have hh : A^2*C≠0 := he ▸ pow_ne_zero 4 hb
  have ha := left_ne_zero_of_mul hh
  have hc := right_ne_zero_of_mul hh
  have hm := congrArg (Polynomial.rootMultiplicity α) he
  rw [show B^4=(B*B)*(B*B) by ring,Polynomial.rootMultiplicity_mul
      (mul_ne_zero (mul_ne_zero hb hb) (mul_ne_zero hb hb)),
      Polynomial.rootMultiplicity_mul (mul_ne_zero hb hb),
      Polynomial.rootMultiplicity_mul hh, sq (A), Polynomial.rootMultiplicity_mul (by rwa [←sq])] at hm
  have ht := (Polynomial.le_rootMultiplicity_iff hc (a:=α) (n:=2*m-1)).mpr h
  apply (Polynomial.le_rootMultiplicity_iff hc (a:=α) (n:=2*m)).mp
  omega
end

section
def Boxed (F : Form k) (d : ℕ) := Raw.index F≤0 ∧ F.totalDegree≤d

theorem Boxed.plus (hf : Boxed F d) (hg : Boxed G d) : Boxed (F+G) d := by
  refine ⟨Finset.sup_le (fun x hx => ?_), (totalDegree_add ..).trans (max_le hf.2 hg.2)⟩
  rcases mem_union.mp (MvPolynomial.support_add hx) with h|h
  · exact (Finset.le_sup (f:=Finsupp.weight Fin.val) h).trans hf.1
  exact (Finset.le_sup (f:=Finsupp.weight Fin.val) h).trans hg.1

theorem Boxed.minus (hf : Boxed F d) (hg : Boxed G d) : Boxed (F-G) d := by
  refine ⟨Finset.sup_le (fun x hx => ?_), (totalDegree_sub ..).trans (max_le hf.2 hg.2)⟩
  rw [sub_eq_add_neg] at hx
  rcases mem_union.mp (MvPolynomial.support_add hx) with h|h
  · exact (Finset.le_sup (f:=Finsupp.weight Fin.val) h).trans hf.1
  rw [MvPolynomial.support_neg] at h
  exact (Finset.le_sup (f:=Finsupp.weight Fin.val) h).trans hg.1

theorem Boxed.times (hf : Boxed F d) (hg : Boxed G e) : Boxed (F*G) (d+e) :=
  ⟨(weightedTotalDegree_mul_le Fin.val F G).trans (Nat.add_le_add hf.1 hg.1),
    (totalDegree_mul ..).trans (Nat.add_le_add hf.2 hg.2)⟩

theorem Boxed.raised (hf : Boxed F d) (n : ℕ) : Boxed (F^n) (n*d) := by
  refine ⟨(weightedTotalDegree_pow_le Fin.val F n).trans ?_,
    (totalDegree_pow ..).trans (Nat.mul_le_mul_left n hf.2)⟩
  rw [show weightedTotalDegree Fin.val F=0 from Nat.eq_zero_of_le_zero hf.1,mul_zero]

theorem Boxed.scale (hf : Boxed F d) (n : ℕ) : Boxed ((n:Form k)*F) d := by
  have hh : Boxed (n:Form k) 0 := by
    rw [←map_natCast (C (σ:=Coord) (R:=Polynomial k))]
    exact ⟨(weightedTotalDegree_C ..).le,(totalDegree_C _).le⟩
  simpa only [zero_add] using hh.times hf

variable {A B C₁ D₁ E₁ : Form k}

theorem inv_size (ha : Boxed A 0) (hb : Boxed B 1) (hc : Boxed C₁ 2) (hd : Boxed D₁ 3)
    (he : Boxed E₁ 4) : Boxed (inv A B C₁ D₁ E₁) 4 :=
  ((((ha.raised 3).times he).minus ((((ha.raised 2).scale 4).times hb).times hd)).plus
    (((ha.scale 6).times (hb.raised 2)).times hc)).minus ((hb.raised 4).scale 3)

theorem disc_size (ha : Boxed A 0) (hb : Boxed B 1) (hc : Boxed C₁ 2) (hd : Boxed D₁ 3)
    (he : Boxed E₁ 4) : Boxed (disc A B C₁ D₁ E₁) 6 :=
  (((((((ha.raised 2).scale 3).times (hd.raised 2)).minus
    ((((ha.scale 2).times hb).times hc).times hd)).plus
    (((hb.raised 2).scale 3).times (hc.raised 2))).minus
    (((hb.raised 3).scale 4).times hd)).plus
    (((ha.scale 4).times (hb.raised 2)).times he)).minus
    ((((ha.raised 2).scale 4).times hc).times he)

theorem free_read (hb : Boxed F n) (hn : n≤14) (hd : pd 0 F=0)
    (hp : lineX α^m ∣ tube α β F) (P : Polynomial k) :
    localX α^m ∣ eval (state P) F := by
  have hz : lineX α^m ∣ F := by
    refine lift_dvd hb.1 hb.2 hn (β:=β) (fun j hj => ?_)
    cases j with
    | zero => simpa only [iter_zero] using hp
    | succ j =>
      rw [iter_next,hd,show iter 0 j (0:Form k) = 0 from by
        by_contra h; exact iter_source 0 h rfl,map_zero]
      exact dvd_zero _
  obtain ⟨G,hg⟩ := hz
  rw [hg,map_mul,map_pow,lineX,eval_C]
  exact dvd_mul_right ..
end

section
variable {A B : Polynomial k}
theorem lin (ha : A.natDegree≤d) (hb : B.natDegree≤e) :
    (A*B).natDegree≤d+e :=
  Polynomial.natDegree_mul_le.trans (Nat.add_le_add ha hb)
theorem pot (n : ℕ) (ha : A.natDegree≤d) : (A^n).natDegree≤n*d := by
  rw [Polynomial.natDegree_pow]
  exact Nat.mul_le_mul_left n ha
theorem scl (n : ℕ) (ha : A.natDegree≤d) : ((n:Polynomial k)*A).natDegree≤d := by
  simpa only [zero_add] using lin (Polynomial.natDegree_natCast (R:=k) n).le ha

theorem inv_height {a b c d e : Polynomial k}
    (ha : a.natDegree≤r) (hb : b.natDegree≤r+n) (hc : c.natDegree≤r+2*n)
    (hd : d.natDegree≤r+3*n) (he : e.natDegree≤r+4*n) :
    (inv a b c d e).natDegree≤4*r+4*n := by
  unfold inv
  refine (Polynomial.natDegree_sub_le ..).trans (max_le
    ((Polynomial.natDegree_add_le ..).trans (max_le
      ((Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)) ?_)) ?_)
  · exact (lin (pot 3 ha) he).trans (by omega)
  · exact (lin (lin (scl 4 (pot 2 ha)) hb) hd).trans (by omega)
  · exact (lin (lin (scl 6 ha) (pot 2 hb)) hc).trans (by omega)
  exact (scl 3 (pot 4 hb)).trans (by omega)

theorem disc_height {a b c d e : Polynomial k}
    (ha : a.natDegree≤r) (hb : b.natDegree≤r+n) (hc : c.natDegree≤r+2*n)
    (hd : d.natDegree≤r+3*n) (he : e.natDegree≤r+4*n) :
    (disc a b c d e).natDegree≤4*r+6*n := by
  unfold disc
  refine (Polynomial.natDegree_sub_le ..).trans (max_le
    ((Polynomial.natDegree_add_le ..).trans (max_le
      ((Polynomial.natDegree_sub_le ..).trans (max_le
        ((Polynomial.natDegree_add_le ..).trans (max_le
          ((Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)) ?_)) ?_)) ?_)) ?_)
  · exact (lin (scl 3 (pot 2 ha)) (pot 2 hd)).trans (by omega)
  · exact (lin (lin (lin (scl 2 ha) hb) hc) hd).trans (by omega)
  · exact (lin (scl 3 (pot 2 hb)) (pot 2 hc)).trans (by omega)
  · exact (lin (scl 4 (pot 3 hb)) hd).trans (by omega)
  · exact (lin (lin (scl 4 ha) (pot 2 hb)) he).trans (by omega)
  exact (lin (lin (scl 4 (pot 2 ha)) hc) he).trans (by omega)
end

section
def LocalGood (α β : k) (m : ℕ) (B C₁ D₁ E₁ : Form k) :=
  lineX α^(1-(10-m)) ∣ tube α β B ∧
  lineX α^(1-(10-m)) ∣ tube α β C₁ ∧
  lineX α^(2-(10-m)) ∣ tube α β D₁ ∧
  lineX α^(3-(10-m)) ∣ tube α β E₁

variable {A B C₁ D₁ E₁ : Form k}

theorem all_sites (ρ : K →+* k) (fam : Family) (hbox : Boxed F n) (hn : n≤14)
    (hstatic : pd 0 F=0) (hnz : eval (state P) F ≠ 0) (hv : v≤4)
    (hgood : ∀ i,10≤μ i → lineX (grid ρ i)^v ∣ tube (grid ρ i) (word ρ fam i) F) :
    v*262144 ≤ 4*(∑ i,(10-μ i)) + (eval (state P) F).natDegree := by
  let z := fun i => if 10≤μ i then v else 0
  have ht := roots_bound (J:=univ) (μ:=z) (grid_inj ρ) hnz (fun i _ => by
    unfold z
    split
    next h => exact free_read hbox hn hstatic (hgood i h) P
    rw [pow_zero]; exact one_dvd _)
  have hh : (∑ _ : I,v) = v*262144 := by simp [IRSProfile.card_index,mul_comm]
  refine le_trans ?_ (Nat.add_le_add_left ht _)
  rw [←hh,mul_sum,←sum_add_distrib]
  exact sum_le_sum (fun i _ => by unfold z; split <;> omega)

theorem hit_last (h : LocalGood α β m B C₁ D₁ E₁) (hp : Polynomial.eval α P=β)
    (hb : eval (state P) B ≠ 0)
    (he : (eval (state P) B)^4 = (eval (state P) A)^2 *
      last (eval (state P) A) (eval (state P) B) (eval (state P) D₁) (eval (state P) E₁)) :
    localX α^(2*(2-(10-m))) ∣
      last (eval (state P) A) (eval (state P) B) (eval (state P) D₁) (eval (state P) E₁) := by
  apply even_order hb he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  unfold last
  apply dvd_sub
  · refine (pow_dvd_pow _ (show 2*(2-(10-m))-1 ≤ 1-(10-m)+(2-(10-m)) by omega)).trans ?_
    rw [pow_add]
    exact mul_dvd_mul (dvd_mul_of_dvd_right (read_order hp h₁) _) (read_order hp h₃)
  · exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega : 2*(2-(10-m))-1≤3-(10-m))).trans
      (read_order hp h₄)) _

theorem last_count
    (hgood : ∀ i, LocalGood (grid ρ i) (word ρ fam i) (μ i) B C₁ D₁ E₁)
    (hb : eval (state P) B≠0)
    (he : (eval (state P) B)^4 = (eval (state P) A)^2 *
      last (eval (state P) A) (eval (state P) B) (eval (state P) D₁) (eval (state P) E₁))
    (hc : J.card=178324) (hs : ∀ i∈J,Polynomial.eval (grid ρ i) P=word ρ fam i) :
    4*178324 ≤ 2*(∑ i,(10-μ i)) +
      (last (eval (state P) A) (eval (state P) B) (eval (state P) D₁) (eval (state P) E₁)).natDegree := by
  have hn := right_ne_zero_of_mul (he ▸ pow_ne_zero 4 hb :
    (eval (state P) A)^2 * last (eval (state P) A) (eval (state P) B)
      (eval (state P) D₁) (eval (state P) E₁) ≠ 0)
  have ht := roots_bound (J:=J) (μ:=fun i => 2*(2-(10-μ i))) (grid_inj ρ) hn
    (fun i hi => hit_last (hgood i) (hs i hi) hb he)
  have hh : (∑ _i ∈ J, 4) = 4*178324 := by simp [hc,mul_comm]
  refine le_trans ?_ (Nat.add_le_add (Nat.mul_le_mul_left 2
    (Finset.sum_le_sum_of_subset (s:=J) (f:=fun i => 10-μ i) (subset_univ _))) ht)
  rw [←hh,mul_sum,←sum_add_distrib]
  exact sum_le_sum (fun _ _ => by omega)
end

section
variable {A B C₁ D₁ E₁ : Form k}

theorem quartic_bound
    (h₀ : pd 0 A=0) (h₁ : pd 0 B=A) (h₂ : pd 0 C₁=2*B)
    (h₃ : pd 0 D₁=3*C₁) (h₄ : pd 0 E₁=4*D₁)
    (hA : Boxed A 0) (hB : Boxed B 1) (hC : Boxed C₁ 2) (hD : Boxed D₁ 3) (hE : Boxed E₁ 4)
    (ha : (eval (state P) A).natDegree≤r) (hb : (eval (state P) B).natDegree≤r+n)
    (hc : (eval (state P) C₁).natDegree≤r+2*n) (hd : (eval (state P) D₁).natDegree≤r+3*n)
    (he : (eval (state P) E₁).natDegree≤r+4*n) (hn : eval (state P) B≠0)
    (hgood : ∀ i, LocalGood (grid ρ i) (word ρ fam i) (μ i) B C₁ D₁ E₁)
    (hj : J.card=178324) (hs : ∀ i∈J,Polynomial.eval (grid ρ i) P=word ρ fam i)
    (hl : altitude (131071+D.natDegree) H = 13*n+r) (hu : n=131071+D.natDegree)
    (ht : D.natDegree≤1007) : 1781041 ≤ budget μ D H 10 := by
  let φ := eval (state P)
  have eqInv : eval (state P) (inv A B C₁ D₁ E₁) = inv (φ A) (φ B) (φ C₁) (φ D₁) (φ E₁) := by
    simp only [inv,φ,map_sub,map_add,map_mul,map_pow,map_ofNat]
  have eqDisc : eval (state P) (disc A B C₁ D₁ E₁) = disc (φ A) (φ B) (φ C₁) (φ D₁) (φ E₁) := by
    simp only [disc,φ,map_sub,map_add,map_mul,map_pow,map_ofNat]
  by_cases hi : inv (φ A) (φ B) (φ C₁) (φ D₁) (φ E₁)=0
  case neg =>
    have hcost := all_sites (μ:=μ) ρ fam (inv_size hA hB hC hD hE) (by decide)
      (inv_static h₀ h₁ h₂ h₃ h₄) (show eval (state P) _ ≠ 0 from fun he => hi (eqInv.symm.trans he))
      (by decide : 3≤4) (fun i hui => by
        have hx := hgood i
        simp only [LocalGood,Nat.sub_eq_zero_of_le hui,Nat.sub_zero,pow_one] at hx
        simp only [inv,map_sub,map_add,map_mul,map_pow,map_ofNat]
        exact inv_div hx.1 hx.2.1 hx.2.2.1 hx.2.2.2)
    rw [eqInv] at hcost
    have := hcost.trans (Nat.add_le_add_left (inv_height ha hb hc hd he) _)
    unfold budget
    omega
  by_cases hj' : disc (φ A) (φ B) (φ C₁) (φ D₁) (φ E₁)=0
  case neg =>
    have hcost := all_sites (μ:=μ) ρ fam (disc_size hA hB hC hD hE) (by decide)
      (disc_static h₀ h₁ h₂ h₃ h₄) (show eval (state P) _ ≠ 0 from fun he => hj' (eqDisc.symm.trans he))
      (by decide : 4≤4) (fun i hui => by
        have hx := hgood i
        simp only [LocalGood,Nat.sub_eq_zero_of_le hui,Nat.sub_zero,pow_one] at hx
        simp only [disc,map_sub,map_add,map_mul,map_pow,map_ofNat]
        exact disc_div hx.1 hx.2.1 hx.2.2.1 hx.2.2.2)
    rw [eqDisc] at hcost
    have := hcost.trans (Nat.add_le_add_left (disc_height ha hb hc hd he) _)
    unfold budget
    omega
  have hzero := disc_eq (φ A) (φ B) (φ C₁) (φ D₁) (φ E₁)
  rw [hj',mul_zero,hi,mul_zero,add_zero] at hzero
  have hne : (3:Polynomial k) ≠ 0 := by
    have hv := (small_unit (k:=k) (n:=3) (by decide) (by decide)).ne_zero
    intro h
    apply hv
    have he : C (3:Polynomial k) = (3:Form k) := by rw [map_ofNat]
    rw [h,map_zero] at he
    exact he.symm
  have haux := eq_zero_of_pow_eq_zero (Or.resolve_left (mul_eq_zero.mp hzero.symm) hne)
  have hfinal := last_eq (φ A) (φ B) (φ C₁) (φ D₁) (φ E₁)
  rw [hi,haux,mul_zero,add_zero,add_zero] at hfinal
  have hcost := last_count hgood hn hfinal hj hs
  have hu' : (last (φ A) (φ B) (φ D₁) (φ E₁)).natDegree≤2*r+4*n :=
    (Polynomial.natDegree_sub_le ..).trans (max_le
      ((lin (scl 2 hb) hd).trans (by omega)) ((lin ha he).trans (by omega)))
  have := hcost.trans (Nat.add_le_add_left hu' _)
  unfold budget
  omega
end

section
def op9 : Cert 6 1 :=
  ⟨⟨9,7,3,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 710235478 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 2 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 2130706431 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1065353214 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((6,2,1),2130706432),((6,3,0),710235478),((7,0,2),1217546533),((7,1,0),608773266),((7,1,1),2),((8,0,0),608773267),((8,0,1),1598029824),((8,1,0),837063241),((9,0,0),321297002)]) (by decide +kernel)⟩

def op12 : Cert 6 1 :=
  ⟨⟨12,9,1,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 710235478 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 2 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 2130706431 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1065353214 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((9,3,0),710235478),((10,1,1),1278423860),((10,2,0),1278423859),((11,0,1),1252597115),((11,1,0),623070215),((12,0,0),1877742693)]) (by decide +kernel)⟩

def op11 : Cert 6 1 :=
  ⟨⟨11,8,2,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 228289975 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 1521933166 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((8,3,0),228289975),((9,2,0),101462211),((10,0,0),1344374297),((10,1,0),1242912086),((11,0,0),793250014)]) (by decide +kernel)⟩
end

section
def pressed (H : Form k) := form 6 1 9 op9.val.act H

theorem step_opp (i : ℕ) :
    iter 0 i (pressed H) = form 6 1 (9+i) op9.val.act H := by
  rw [pressed,form,form,iter_sum]
  refine sum_congr rfl fun B hB => ?_
  have he := (mem_peaks.mp (List.mem_toFinset.mp hB)).1
  have ht : mass B≤9 := by unfold mass; unfold wt at he; omega
  rw [iter_num,amp_const,iter_factor,slice_eq,slice_eq,iter_join,
    show i+(9-mass B)=9+i-mass B by omega]

theorem step_height (hp : P.natDegree≤d) (i : ℕ) :
    (eval (state P) (iter 0 i (pressed H))).natDegree ≤ altitude d H - (9+i)*d := by
  rw [step_opp,form,map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun B hb => ?_
  by_cases hn : sliceD (9+i) B H = 0
  · simp [hn]
  have he := (mem_peaks.mp (List.mem_toFinset.mp hb)).1
  have ht : mass B≤9+i := by unfold mass; unfold wt at he; omega
  have hx := cut_cost hn d
  rw [idx_deg _ B ht] at hx
  rw [amp_const,←map_natCast (C (σ:=Coord) (R:=Polynomial k)),map_mul,map_mul,
    eval_C,eval_C,←map_natCast (Polynomial.C (R:=k))]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C,zero_add]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C,zero_add]
  exact (read_degree hp _).trans (Nat.le_sub_of_add_le hx)

theorem step_box (hh : Boxed F 4) (i : ℕ) : Boxed (iter 0 i F) (4-i) := by
  induction i with
  | zero => simpa only [iter_zero,Nat.sub_zero]
  | succ i ih =>
    refine ⟨?_,Finset.sup_le fun x hx => ?_⟩
    · rw [iter_more]
      exact index_lo 0 ih.1
    have hv : (x+Finsupp.single (0:Coord) (i+1)).degree ≤ 4 :=
      (le_totalDegree (step_mem 0 (i+1) hx)).trans hh.2
    rw [map_add Finsupp.degree] at hv
    have h : (Finsupp.single (0:Coord) (i+1)).degree=i+1 := by simp
    rw [h] at hv
    change x.degree ≤ 4-(i+1)
    omega

theorem step_good (hu : Raw.index H≤6) (ht : Clipped.endWeight H≤1)
    (hp : lineX α^m ∣ tube α β H) (hi : Raw.index (pressed H)≤0) :
    LocalGood α β m (iter 0 3 (pressed H)) (2*iter 0 2 (pressed H))
      (6*iter 0 1 (pressed H)) (24*pressed H) := by
  have h9 : lineX α^(min m 10-7) ∣ tube α β (pressed H) := op9.property.2 hu ht hp
  have h12 : lineX α^(min m 10-9) ∣ tube α β (iter 0 3 (pressed H)) := by
    rw [step_opp]
    exact op12.property.2 hu ht hp
  unfold LocalGood
  rw [map_mul,map_mul,map_mul]
  exact ⟨(pow_dvd_pow _ (by omega)).trans h12,
    dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega)).trans (flat_tube hi h9 2)) _,
    dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega)).trans (flat_tube hi h9 1)) _,
    dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega)).trans h9) _⟩

theorem witness (g : Inlet ρ fam R E) (hh : PrimeCase fam jets R H)
    (hu : Raw.index H=6) (hf : Boxed F 1) (hn : F≠0) :
    ∃ z∈fam.labels, eval (state ((fam.g z).map ρ)) F ≠ 0 := by
  have hnd : ¬ H ∣ F := by
    intro he
    have := Raw.index_factor hn he
    have := hf.1
    omega
  obtain ⟨table⟩ := g.table
  by_contra! he
  exact hh.high.not_ge (regular_section hh.toRich table.toSetup
    (full_box.mpr ⟨hf.2.trans (by decide : 1≤256),hf.1.trans (by decide : 0≤111)⟩)
    hnd (fun z hz _ _ => he z hz)).le
end

section
theorem extracted (τ : Trace ρ fam D S) (g : Inlet ρ fam R E) (hh : PrimeCase fam jets R H)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree=13)
    (hn : iter 0 4 (pressed H) ≠ 0) : 1781041 ≤ budget μ D H 10 := by
  let F := pressed H
  let n := 131071+D.natDegree
  let r := altitude n H - 13*n
  have hL : altitude n H=13*n+r := by
    have hd := altitude_degree n hh.prime.ne_zero
    rw [hb] at hd
    unfold r
    omega
  have hbox : Boxed F 4 := form_size (o:=op9.val) op9.property hu.le
    (show Level H 6 13 from fun x hx _ => (le_totalDegree hx).trans hb.le)
  have hA : Boxed (iter 0 4 F) 0 := step_box hbox 4
  have hB : Boxed (iter 0 3 F) 1 := step_box hbox 3
  have hC : Boxed (iter 0 2 F) 2 := step_box hbox 2
  have hD : Boxed (iter 0 1 F) 3 := step_box hbox 1
  have hn' : iter 0 3 F ≠ 0 := by
    intro he
    change iter 0 (3+1) F≠0 at hn
    rw [iter_more,he,map_zero] at hn
    exact hn rfl
  obtain ⟨z,hz,hne⟩ := witness g hh hu hB hn'
  obtain ⟨J,hj,hs⟩ := chosen ρ fam hz
  let P := (fam.g z).map ρ
  have hdeg : P.natDegree ≤ n := (Polynomial.natDegree_map_le ..).trans (τ.fits z hz)
  have read (i : ℕ) : (eval (state P) (iter 0 i F)).natDegree ≤ altitude n H - (9+i)*n :=
    step_height hdeg i
  have a0 : pd 0 (iter 0 4 F)=0 :=
    pderiv_eq_zero_of_degreeOf_eq_zero
      (Nat.eq_zero_of_le_zero ((degreeOf_le_totalDegree ..).trans hA.2))
  refine quartic_bound (P:=P) (n:=n) (r:=r) a0 (show pd 0 (iter 0 3 F)=_ from
    (iter_more 0 3 F).symm) ?_ ?_ ?_ hA hB (hC.scale 2) (hD.scale 6) (hbox.scale 24)
    ?_ ?_ ?_ ?_ ?_ hne (fun i => step_good hu.le ht (hp i).divides hbox.1)
    hj hs hL rfl τ.short
  · rw [pderiv_mul,pd_nat,zero_mul,zero_add,←iter_more];rfl
  · rw [pderiv_mul,pd_nat,zero_mul,zero_add,←iter_more]
    norm_num;ring
  · rw [pderiv_mul,pd_nat,zero_mul,zero_add,iter_more,iter_zero]
    norm_num;ring
  · exact (read 4).trans (by omega)
  · exact (read 3).trans (by omega)
  · rw [map_mul,map_natCast]
    exact scl 2 ((read 2).trans (by omega))
  · rw [map_mul,map_natCast]
    exact scl 6 ((read 1).trans (by omega))
  rw [map_mul,map_natCast]
  have ht' := read 0
  rw [iter_zero] at ht'
  exact scl 24 (ht'.trans (by omega))
end

section
theorem top_cases (hs : topSlope H≤16) {B : Cell} (hb : B∈peaks 6 1)
    (hn : front 13 H B≠0) : B=(0,3,0) ∨ B=(1,1,1) := by
  have hm := front_cap (show topSlope H=topSlope H+0 from rfl) B hb hn
  obtain ⟨hx,hy⟩ := mem_peaks.mp hb
  rcases B with ⟨a,b,c⟩
  simp only [mass,wt] at hm hx hy
  simp only [Prod.mk.injEq]
  omega

theorem primary (hs : topSlope H≤16) (hn : front 13 H (0,3,0)≠0) :
    form 6 1 11 op11.val.act H≠0 := by
  refine iter_source 0 (n:=13-op11.val.len) ?_
  change iter 0 (13-op11.val.len) (form 6 1 op11.val.len op11.val.act H) ≠ 0
  rw [lead_eq op11.property (by decide)]
  rw [sum_eq_single_of_mem (0,3,0) (by decide)]
  · have hc : (op11.val.act (0,3,0):Form k)≠0 :=
      (small_unit (k:=k) (n:=op11.val.act (0,3,0)) (by decide) (by decide)).ne_zero
    exact mul_ne_zero hc hn
  intro B hb hne
  by_cases he : front 13 H B=0
  · rw [he,mul_zero]
  obtain rfl := (top_cases hs (List.mem_toFinset.mp hb) he).resolve_left hne
  rw [show op11.val.act (1,1,1)=0 by decide,Nat.cast_zero,zero_mul]

theorem secondary (hs : topSlope H≤16) (hn : front 13 H (0,3,0)=0)
    (h : ∃ B ∈ peaks 6 1, front 13 H B ≠ 0) : iter 0 4 (pressed H)≠0 := by
  obtain ⟨B,hb,hne⟩ := h
  have hB := (top_cases hs hb hne).resolve_left (fun hz => hne (hz.symm ▸ hn))
  subst B
  change iter 0 (13-op9.val.len) (form 6 1 op9.val.len op9.val.act H) ≠ 0
  rw [lead_eq op9.property (by decide)]
  rw [sum_eq_single_of_mem (1,1,1) (by decide)]
  · exact mul_ne_zero (small_unit (k:=k) (n:=op9.val.act (1,1,1)) (by decide) (by decide)).ne_zero hne
  intro B hb hne
  by_cases he : front 13 H B=0
  · rw [he,mul_zero]
  obtain rfl := (top_cases hs (List.mem_toFinset.mp hb) he).resolve_right hne
  rw [hn,mul_zero]
end

section
/-- Only two cells can be present at degree 13, slope at most 16.
If the cubic in coordinate two is present, the length-11 operator suffices.
Otherwise the quartic has nonzero leading coefficient. -/
theorem highest (τ : Trace ρ fam D S) (g : Inlet ρ fam R E) (hh : PrimeCase fam jets R H)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree=13)
    (hs : topSlope H≤16) (hq : summit H=13) : 1781041 ≤ budget μ D H 10 := by
  by_cases hn : front 13 H (0,3,0)=0
  · refine extracted τ g hh hp hu ht hb (secondary hs hn ?_)
    have he : (H.support.filter fun x => ord x=6).Nonempty := by
      obtain ⟨x,hx,h⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hh.prime.ne_zero)
        (fun x => ord x)
      exact ⟨x,mem_filter.mpr ⟨hx,h.symm.trans hu⟩⟩
    obtain ⟨x,hx,he'⟩ := Finset.exists_mem_eq_sup _ he (fun x => x.degree)
    obtain ⟨hx,hw⟩ := mem_filter.mp hx
    exact front_ne hx hw ht (he'.symm.trans hq) (by decide)
  have core := unit_price τ g hh hp hu.symm (by decide) ht
    (show Level H 6 13 from fun x hx _ => (le_totalDegree hx).trans hb.le)
    (by decide) hb.ge op11.property (by decide) (by decide) (primary hs hn) 10
  exact (by decide +kernel : 1781041 ≤ fee op11.val 10 13).trans core
end

end Quart

/- At degree 11 the rows of price at least 1805482 for order 10
and those of price at least 2023392 for order 11 span the five
possible leading cells together. Each interval is covered twice,
so one need not select the winning order before computing precision. -/
def Blend (u h q cap : ℕ) : Prop :=
  ∀ {k : Type} [Field k] [CharP k 2130706433] (vec : Cell → Form k),
  (∀ B ∈ peaks u h, vec B ≠ 0 → mass B ≤ cap) →
  (∃ B ∈ peaks u h, vec B ≠ 0) →
  ∃ o : Cert u h, o.val.len ≤ q ∧ q-o.val.len ≤ 14 ∧ (1805482 ≤ fee o.val 10 q ∨ 2023392 ≤ fee o.val 11 q) ∧
    (∑ B ∈ (peaks u h).toFinset, (o.val.act B : Form k)*vec B) ≠ 0

def BlendTest (u h q cap : ℕ) (W : Cell → List (Cert u h × ℕ)) : Bool :=
  (peaks u h).all fun A =>
    decide (cap < mass A) ||
    ((W A).all (fun t => decide (t.1.val.len ≤ q ∧ q-t.1.val.len ≤ 14 ∧ (1805482 ≤ fee t.1.val 10 q ∨ 2023392 ≤ fee t.1.val 11 q))) &&
    (peaks u h).all (fun B => decide (cap < mass B) ||
      linear (W A) (fun t => t.val.act B) % 2130706433 ==
      (if A.1 = B.1 ∧ A.2.1=B.2.1 ∧ A.2.2=B.2.2 then 1 else 0)))

theorem blended {W : Cell → List (Cert u h × ℕ)} (ht : BlendTest u h q s W = true) :
    Blend u h q s := by
  intro k _ _ vec hs hz
  obtain ⟨A,ha,hne⟩ := hz
  have hle := hs A ha hne
  have ht' := List.all_eq_true.mp ht A ha
  simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ht'
  obtain ⟨hr,hc⟩ := ht'.resolve_left (Nat.not_lt.mpr hle)
  by_contra! hzero
  have he (t : Cert u h × ℕ) (hh : t ∈ W A) :
      (0 : Form k) ∣ ∑ B ∈ (peaks u h).toFinset, (t.1.val.act B : Form k)*vec B := by
    obtain ⟨hb,hd,hf⟩ := hr t hh
    rw [hzero _ hb hd hf,zero_dvd_iff]
  have hh := linear_sum (W A) (peaks u h).toFinset (fun t B => t.val.act B) vec he
  rw [zero_dvd_iff] at hh
  apply hne
  refine Eq.trans ?_ hh
  rw [sum_eq_single_of_mem A (List.mem_toFinset.mpr ha)]
  · have he' := (hc A ha).resolve_left (Nat.not_lt.mpr hle)
    rw [←co_mod (k:=k) (linear _ _),he',if_pos ⟨rfl,rfl,rfl⟩,Nat.cast_one,one_mul]
  intro B hb hba
  have hb' := List.mem_toFinset.mp hb
  by_cases hbz : vec B=0
  · rw [hbz,mul_zero]
  have hno : ¬ (A.1=B.1 ∧ A.2.1=B.2.1 ∧ A.2.2=B.2.2) := by
    rintro ⟨h₁,h₂,h₃⟩
    exact hba (Prod.ext h₁ (Prod.ext h₂ h₃)).symm
  have he' := (hc B hb').resolve_left (Nat.not_lt.mpr (hs _ hb' hbz))
  rw [←co_mod (k:=k) (linear _ _),he',if_neg hno,Nat.cast_zero,zero_mul]


def forkOp0 : Cert 6 1 :=
  ⟨⟨10,8,3,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 1927782011 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 913159901 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 1420470954 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 2130706431 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((7,2,1),608773266),((7,3,0),1927782011),((8,0,2),1674126483),((8,1,0),304386633),((8,1,1),913159901),((9,0,0),1893961274),((9,0,1),473490318),((9,1,0),1420470955),((10,0,0),388938476)]) (by decide +kernel)⟩

def forkOp1 : Cert 6 1 :=
  ⟨⟨10,8,3,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 1927782011 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 913159901 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 1065353215 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 1420470954 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((6,4,0),532676608),((7,2,1),608773266),((7,3,0),1927782012),((8,0,2),1674126483),((8,1,0),989256558),((8,1,1),913159901),((8,2,0),1065353215),((9,0,0),651049188),((9,0,1),473490318),((9,1,0),177558870),((10,0,0),985028966)]) (by decide +kernel)⟩

def forkOp2 : Cert 6 1 :=
  ⟨⟨11,8,2,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 228289975 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 1521933166 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((8,3,0),228289975),((9,2,0),101462211),((10,0,0),1344374297),((10,1,0),1242912086),((11,0,0),793250014)]) (by decide +kernel)⟩

def forkOp3 : Cert 6 1 :=
  ⟨⟨9,7,3,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 710235478 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 2 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 2130706431 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1065353214 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((6,2,1),2130706432),((6,3,0),710235478),((7,0,2),1217546533),((7,1,0),608773266),((7,1,1),2),((8,0,0),608773267),((8,0,1),1598029824),((8,1,0),837063241),((9,0,0),321297002)]) (by decide +kernel)⟩

def forkOp4 : Cert 6 1 :=
  ⟨⟨9,7,3,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 994329669 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 1704565148 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 1278423858 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 426141285 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((5,4,0),213070643),((6,2,1),1278423859),((6,3,0),142047097),((7,0,2),1400178513),((7,1,0),304386633),((7,1,1),1704565148),((7,2,0),1278423858),((8,0,0),1369739850),((8,0,1),426141286),((8,1,0),1978513117),((9,0,0),1378195034)]) (by decide +kernel)⟩

theorem fork11 : Blend 6 1 11 5 :=
  blended (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(forkOp4,1420470962),(forkOp0,16),(forkOp1,2130706417),(forkOp2,28),(forkOp3,1420470950)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(forkOp3,1538843537),(forkOp0,177558865),(forkOp1,355117738),(forkOp2,710235473),(forkOp4,2071520145)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(forkOp0,1420470952),(forkOp1,710235481),(forkOp4,1420470952),(forkOp3,1420470958)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(forkOp1,2130706427),(forkOp0,532676609),(forkOp3,2130706432),(forkOp4,5)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(forkOp0,2130706431),(forkOp1,2),(forkOp4,710235476),(forkOp3,710235479)] else
    []) (by decide +kernel)

theorem fork_reserve (τ : Trace ρ fam D S) (g : Inlet ρ fam R E) (hh : PrimeCase fam jets R H)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1)
    (ho : summit H%2=1) (hq₀ : summit H≤11) (hs₀ : topSlope H≤16) :
    1805482 ≤ budget μ D H 10 ∨ 2023392 ≤ budget μ D H 11 := by
  have he : (H.support.filter fun x => ord x=6).Nonempty := by
    obtain ⟨x,hx,h⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hh.prime.ne_zero)
      (fun x => ord x)
    exact ⟨x,mem_filter.mpr ⟨hx,h.symm.trans hu⟩⟩
  obtain ⟨x,hx,hmax⟩ := exists_max_image _ (fun x => x.degree) he
  obtain ⟨hx,hw⟩ := mem_filter.mp hx
  have hq : Level H 6 x.degree := fun v hv he => hmax v (mem_filter.mpr ⟨hv,he⟩)
  have hsum : summit H=x.degree := le_antisymm (Finset.sup_le hmax)
    (Finset.le_sup (f:=fun x : Shape => x.degree) (mem_filter.mpr ⟨hx,hw⟩))
  have hlow : 3≤x.degree := by
    have hz := (Finset.le_sup (f:=Finsupp.weight Clipped.tag) hx).trans ht
    rw [Clipped.tag_eq] at hz
    rw [ord_eq] at hw
    rw [deg_eq]
    omega
  have hc : topSlope H = topSlope H + 0 := rfl
  have hh' : x.degree≤15 := by omega
  have base (q s n : ℕ) (hd : x.degree=q) (hr : Rank 6 1 10 q s n) (hv : 1805482≤n)
      (hw' : min 6 (min q (topSlope H+0-q)) ≤ s) : 1805482 ≤ budget μ D H 10 := by
    subst q
    exact hv.trans (price_of_rank τ g hh hp hu.symm (by decide) ht hc hq hh' hx hw rfl hr hw')
  have hcases : x.degree=3 ∨ x.degree=5 ∨ x.degree=7 ∨ x.degree=9 ∨ x.degree=11 := by omega
  rcases hcases with h|h|h|h|h
  · exact Or.inl (base _ _ _ h rank28 (by decide) (by omega))
  · exact Or.inl (base _ _ _ h rank31 (by decide) (by omega))
  · exact Or.inl (base _ _ _ h rank34 (by decide) (by omega))
  · exact Or.inl (base _ _ _ h rank36 (by decide) (by omega))
  rw [h] at hq
  obtain ⟨o,hl,ha,hp',hne⟩ := fork11 (front 11 H)
    (fun B hB hne => (front_cap hc B hB hne).trans (by omega)) (front_ne hx hw ht h (by decide))
  rw [←lead_eq o.property hl] at hne
  have core := unit_price τ g hh hp hu.symm (by decide) ht hq (by decide)
    (h.ge.trans (le_totalDegree hx)) o.property hl ha (iter_source 0 hne)
  exact hp'.imp (fun h => h.trans (core 10)) (fun h => h.trans (core 11))

end Tens


open Aster71.Step14
namespace Tens
def bid (b g : ℕ) := if b=13 ∧ g=3 then 1781041 else 1805482

def bonus (b g m : ℕ) : Stipend :=
  ⟨fun i => if i=m then if m=10 then bid b g else 2023392 else 0, fun _ => 15⟩

def bet (f : Info) (g m : ℕ) (x : Bevel.Window) : Stipend :=
  if stipendFits (bonus f.b g m) x then bonus f.b g m else f.fundFor g x

def accept (f : Info) (g m : ℕ) (s : Aster71.Step14.Sheet) (x : Bevel.Window) :=
  s.test f g && decide (s.cut≤x.trim ∧ (s.z=s.w → s.p=s.w)) &&
  x.basic (bet f g m x) f.b f.u g s.a s.w s.z s.p (s.tip f) (s.edge f) s.l s.d s.c

def cover (f : Info) (g m i j : ℕ) :=
  ∀ L, i≤L → L<j → ∃ s : Aster71.Step14.Sheet,∃ x : Bevel.Window,
    x.lower≤L ∧ L≤x.upper ∧ accept f g m s x=true

def walk (f : Info) (g m i j : ℕ) : List (Aster71.Step14.Sheet × Bevel.Window) → Bool
  | [] => decide (j≤ i)
  | (s,x)::xs => decide (x.lower≤ i) && accept f g m s x && walk f g m (x.upper+1) j xs

theorem walked {f : Info} {xs : List (Aster71.Step14.Sheet × Bevel.Window)}
    (hh : walk f g m i j xs=true) : cover f g m i j := by
  intro L hl hr
  induction xs generalizing i with
  | nil => simp only [walk,decide_eq_true_eq] at hh; omega
  | cons a xs ih =>
    obtain ⟨s,x⟩ := a
    rw [walk,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hh
    by_cases hu : L≤x.upper
    · exact ⟨s,x,hh.1.1.trans hl,hu,hh.1.2⟩
    exact ih hh.2 (by omega)

theorem cover_join {f : Info} (h₁ : cover f g m i j) (h₂ : cover f g m j l) :
    cover f g m i l := by
  intro L hl hr
  rcases lt_or_ge L j with h|h
  · exact h₁ L hl h
  exact h₂ L h hr

end Tens
def Forked (b r g i j : ℕ) :=
  b≤13 ∧ b+g≤16 ∧ (b≤12 ∨ b+g≤15 ∨ (b=13 ∧ g=3)) ∧
  Tens.cover ⟨b,6,r,1,2,2⟩ g 10 i j ∧
  Tens.cover ⟨b,6,r,1,2,2⟩ g 11 i j

open Clipped
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
variable {x : Bevel.Window} {sheet : Aster71.Step14.Sheet}
/- Linear107.lin14 with an explicit stipend and a fixed precision function. -/
private theorem Trace.fork_window (m : ℕ) (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H)
    (hgate : floorCash (Raw.index H) ≤ cash H.totalDegree (Raw.index H))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1)
    (hmix : pderiv 2 (pderiv 3 (toE H))≠0)
    (hpair : Bevel.topPair H=r) (hs : topSlope H=H.totalDegree+j)
    (hm : Means ρ fam E H (data14 H r 1 2 2))
    (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (due : (Tens.bet (data14 H r 1 2 2) j m x).met (altitude (131071+D.natDegree) H) D.natDegree μ)
    (hc : Tens.accept (data14 H r 1 2 2) j m sheet x=true)
    (hl : x.lower ≤ altitude (131071+D.natDegree) H)
    (hr : altitude (131071+D.natDegree) H ≤ x.upper) : False := by
  let f := data14 H r 1 2 2
  have htop : Clipped.endWeight (toE H) ≤ 1 := (Clipped.base_top _).le.trans ht
  have hz : Clipped.endWeight (toE H) = 1 := le_antisymm htop (mixedIndex14 hmix).1
  have hz' : Clipped.endWeight H=1 := (Clipped.base_top (E:=E) _).symm.trans hz
  rw [Tens.accept,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨htest,hcut,hpad⟩,hwin⟩ := hc
  change sheet.line f j=true at htest
  rw [Aster71.Step14.Sheet.line,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at htest
  obtain ⟨⟨⟨_,hb₁,hw₁,hj⟩,hpage⟩,hrest⟩ := htest
  obtain ⟨page,permit,hchain⟩ := Affine.linearPage_basic hpage
  have hwin' : x.basic (Tens.bet f j m x) H.totalDegree (Raw.index H) j sheet.a sheet.w sheet.z sheet.p
      (sheet.tip f) (sheet.edge f) sheet.l sheet.d sheet.c=true := hwin
  obtain ⟨hguard,hstep,hallow,plan⟩ := Bevel.Window.basic_sound hwin' τ.tight hl hr
    (altitude_degree _ hh.prime.ne_zero)
  have hq : Banner.widthLin (toE H) ≤ 3 := by
    refine Koala73.Loom.cap_equiv.mpr fun x hx => ?_
    have h₁ : Contact.ord x≤6 := (Koala73.Loom.highest Fin.val (toE H) _ hx).trans
      (hh.full.index.le.trans hu.le)
    have h₂ : Finsupp.weight Clipped.tag x≤1 := (Koala73.Loom.highest Clipped.tag (toE H) _ hx).trans htop
    rw [Clipped.tag_eq] at h₂
    rw [Contact.ord_eq] at h₁
    change Banner.tailLin x ≤ 3
    rw [Banner.tail_eqLin]
    omega
  have hw := le_antisymm hq (Plane.mixed_widthLin hmix)
  obtain ⟨L,hL',hAL,φ,hφ,hff⟩ := field hh.full.prime
  have hpay := Bevel.Window.licensed hguard hr due
  have ht₀ : Clipped.endWeight H≤sheet.tip f ∧
      (Clipped.endWeight H=sheet.tip f ∨ sheet.w-Raw.index H≤sheet.z-sheet.tip f) ∧
      Bevel.topPair H≤sheet.edge f ∧
      (Bevel.topPair H=sheet.edge f ∨ sheet.w-Raw.index H≤sheet.p-sheet.edge f) := by
    unfold Aster71.Step14.Sheet.tip Aster71.Step14.Sheet.edge
    by_cases he : sheet.z=sheet.w
    · rw [if_pos he,if_pos he,he,hpad he]
      exact ⟨(Bevel.index_caps H).1,Or.inr le_rfl,(Bevel.index_caps H).2,Or.inr le_rfl⟩
    rw [if_neg he,if_neg he]
    exact ⟨ht,Or.inl hz',hpair.le,Or.inl hpair⟩
  obtain ⟨ht₀,hz₀,hp₀,hp₁⟩ := ht₀
  have allowed (d : ℕ) (hd : d≤x.trim) :
      SlopeTrim.FrameBounds.allows ⟨sheet.a,sheet.w,sheet.z,sheet.p,sheet.a+sheet.w-d⟩ (toE H) := by
    unfold SlopeTrim.FrameBounds.allows
    dsimp only
    rw [base_degree,base_index,Clipped.base_top,SlopeTrim.base_pair,SlopeTrim.base_slope,hs]
    exact ⟨plan.meter.size,plan.meter.width,ht₀.trans plan.meter.cap,hp₀.trans plan.meter.joint,
      plan.meter.sloped.trans (Nat.sub_le_sub_left hd _)⟩
  have hp' : Bevel.topPair (toE H)=r := (SlopeTrim.base_pair _).trans hpair
  have hs' : Bevel.topSlope (toE H)=H.totalDegree+j := (SlopeTrim.base_slope _).trans hs
  have hi' : idx (toE H)=6 := (base_index _).trans hu
  have hoff : (fun i => payAt x.level x.stride 0 (μ i)) = fun i => x.level-x.stride*μ i := by
    funext i
    simp [payAt,Sprig.supplement]
  obtain ⟨table⟩ := g.table
  have hpage' : Affine.Basics (Affine.lane f.lane) H.totalDegree (Raw.index H) sheet.a sheet.w sheet.l sheet.d :=
    hu.symm ▸ page
  have hpermit : LinearPermit H.totalDegree (Raw.index H) sheet.a sheet.w sheet.alt := hu.symm ▸ permit
  by_cases hzero : sheet.cut=0
  · rw [if_pos hzero] at hrest
    rw [Aster71.Step14.Sheet.bare,Bool.and_eq_true,decide_eq_true_eq] at hrest
    have hA : SlopeTrim.FrameBounds.allows ⟨sheet.a,sheet.w,sheet.z,sheet.p,sheet.a+sheet.w⟩ (toE H) :=
      allowed 0 (Nat.zero_le _)
    have hand := SlopeTrim.Bare.direct hrest.1.1 hrest.1.2 hw₁ hb₁ hj hφ
      (base_ne hh.prime.ne_zero) hA (base_degree _) hi' hz hp' hs' hw
    have charge := Nodes.double_bound hand (by decide : 0<9) hrest.2
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := SlopeTrim.weighted_vault hh.toAtom τ.positive ht₀ hz₀ hp₀ hp₁ hs
      (Nat.sub_le _ _) SlopeTrim.linear_ord (bdr:=sheet.fast.cost 5 9) (π:=S.swap sheet.l)
      (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hpay hφ plan charge
    rw [hoff] at hy
    have ho : Affine.MixedLin f.lane H.totalDegree (Raw.index H) sheet.alt 0 sheet.l sheet.d n
        (sheet.fast.cost 5 9 n) := by
      rw [hu]
      have hk : 3*n/4≤6*sheet.w/(6*radius 6) := by rw [show 6*radius 6=6 by decide];omega
      obtain ⟨s,y,hs,hy,hO⟩ := Affine.line_march page.positive hk hchain
      rw [Nodes.cost,bdr,show 6*radius 5=12 by decide,show 9*n/12=3*n/4 by omega]
      exact ⟨s,y,by omega,hy,hO⟩
    exact rejectMExtra (χ:=f.lane) hh.full table hh.large hgate hm.money hh.band (hh.toAtom.short g.seed)
      hpermit htop hmix hw hφ hff ρ h₀ (SlopeTrim.widen_linear hroof) hpage' ho
      τ.tight hstep (fun z hz i j h₁ h₂ => τ.further hh (by omega) hμ hφ hallow hy hz h₁ h₂)
  rw [if_neg hzero] at hrest
  simp only [Aster71.Step14.Sheet.paired,Bool.and_eq_true,decide_eq_true_eq] at hrest
  obtain ⟨⟨hr₂,hz₂,hp₂,hy₂,hY₂,hy₃,hY₃,hg⟩,hnodes⟩ := hrest
  have hA := allowed sheet.cut hcut
  rw [hz₂,hp₂] at hA
  have hp₂' : Bevel.topPair (toE H)=2 := hp'.trans hr₂
  have hand := SlopeTrim.PairOrder.direct page.large hy₂ hY₂ page.residual hy₃ hY₃ hw₁ hb₁ hg
    hφ (base_ne hh.prime.ne_zero) hA (base_degree _) hi' hz hp₂' hs'
  have charge := Nodes.bound hand (by decide : 0<6) hnodes
  let A : SlopeTrim.FrameBounds := ⟨sheet.a,sheet.w,sheet.z,sheet.p,sheet.a+sheet.w-sheet.cut⟩
  have charge' : ∑ t ∈ range (sheet.w+1),SlopeTrim.increment A (A.residual (toE H)) DoubleCut.tag
      (Bevel.topPair (toE H)) t*sheet.fast.cost 6 6 t ≤ sheet.c := by
    unfold A
    rw [hz₂,hp₂]
    exact charge
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := SlopeTrim.weighted_vault hh.toAtom τ.positive ht₀ hz₀ hp₀ hp₁ hs
    (Nat.sub_le_sub_left hcut _) SlopeTrim.tag_ord (bdr:=sheet.fast.cost 6 6) (π:=S.swap sheet.l)
    (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hpay hφ plan charge'
  rw [hoff] at hy
  rw [hz₂,hp₂] at hroof
  have ho : Affine.MixedPair f.lane H.totalDegree (Raw.index H) sheet.alt 0 sheet.l sheet.d n
      (sheet.fast.cost 6 6 n) := by
    rw [hu]
    have hk : 6*n/(6*radius 6)≤6*sheet.w/(6*radius 6) :=
      Nat.div_le_div_right (Nat.mul_le_mul_left 6 hn)
    obtain ⟨s,y,hs,hy,hO⟩ := Affine.line_march page.positive hk hchain
    rw [show 6*radius 6=6 by decide] at hs
    exact ⟨s,y,by omega,hy,hO⟩
  have hW : DoubleCut.spanIndex 2 (toE H)=4 := (SlopeTrim.span_two _).trans (by rw [hp₂'])
  exact rejectPairExtra (χ:=f.lane) hh.full table hh.large hgate hm.money hh.band (hh.toAtom.short g.seed)
    hpermit htop hmix hW hφ hff ρ h₀ (SlopeTrim.widen_tag hroof) hpage' ho
    τ.tight hstep (fun z hz i j h₁ h₂ => τ.further hh (by omega) hμ hφ hallow hy hz h₁ h₂)


theorem Trace.fork14 (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H)
    (hgate : floorCash (Raw.index H) ≤ cash H.totalDegree (Raw.index H))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1)
    (hmix : pderiv 2 (pderiv 3 (toE H))≠0)
    (hs : topSlope H=H.totalDegree+v)
    (hm : Means ρ fam E H (data14 H (Bevel.topPair H) 1 2 2))
    (ho : summit H%2=1)
    (hl : i≤ altitude (131071+D.natDegree) H) (hr : altitude (131071+D.natDegree) H<j)
    (hc : Forked H.totalDegree (Bevel.topPair H) v i j) : False := by
  let f := data14 H (Bevel.topPair H) 1 2 2
  obtain ⟨hb,hs',hlow,h10,h11⟩ := hc
  have hq : summit H ≤ 11 ∨ (H.totalDegree=13 ∧ v=3 ∧ summit H=13) := by
    have hmax : summit H ≤ H.totalDegree := Finset.sup_le fun x hx =>
      le_totalDegree (mem_filter.mp hx).1
    by_cases hex : H.totalDegree=13 ∧ v=3
    · omega
    have hh' : summit H ≤ 12 := by
      apply Finset.sup_le
      intro x hx
      obtain ⟨hx,hw⟩ := mem_filter.mp hx
      have ht' := (Finset.le_sup (f:=Finsupp.weight Clipped.tag) hx).trans ht
      have hw' := (Finset.le_sup (f:=Finsupp.weight Bevel.slope) hx).trans hs.le
      have hd : x.degree≤H.totalDegree := le_totalDegree hx
      rw [Clipped.tag_eq] at ht'
      rw [ord_eq] at hw
      rw [slope_eq] at hw'
      omega
    omega
  choose μ hμ using fun a => precision_exists hh.toAtom (grid ρ a) (word ρ fam a)
  have pick (m : ℕ) (h : Tens.cover ⟨H.totalDegree,6,Bevel.topPair H,1,2,2⟩ v m i j)
      (due : (Tens.bonus H.totalDegree v m).met (altitude (131071+D.natDegree) H) D.natDegree μ) : False := by
    rw [←hu] at h
    obtain ⟨s,x,h₁,h₂,hc⟩ := h _ hl hr
    refine τ.fork_window m g hh hgate hu ht hmix rfl hs hm hμ ?_ hc h₁ h₂
    unfold Tens.bet
    split
    · exact due
    exact τ.grant g hh hm rfl rfl hs (by intro h; cases h) (fun _ => ⟨hu,ht⟩)
      (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (fun _ => ⟨hb,ho⟩) hμ x
  have hfork : Tens.bid H.totalDegree v ≤ Tens.budget μ D H 10 ∨
      2023392 ≤ Tens.budget μ D H 11 := by
    rcases hq with hq|⟨he,hv,hq⟩
    · exact (Tens.fork_reserve τ g hh hμ hu ht ho hq (hs.le.trans hs')).imp_left
        (le_trans (by unfold Tens.bid; split <;> decide))
    rw [Tens.bid,if_pos ⟨he,hv⟩]
    exact Or.inl (Tens.Quart.highest τ g hh hμ hu ht he (hs.le.trans hs') hq)
  rcases hfork with h|h
  · apply pick 10 h10
    intro M
    by_cases he : M=10
    · subst M; exact h
    simp [Tens.bonus,he]
  apply pick 11 h11
  intro M
  by_cases he : M=11
  · subst M; exact h
  simp [Tens.bonus,he]

namespace Tens
private def fs0 : Aster71.Step14.Sheet := ⟨650000,265982,265982,265982,0,7800000,6825,1356837917959682614914907,704403,94955,⟨28642401,[⟨1,28642891⟩,⟨2,28643380⟩,⟨3,29006166⟩,⟨6403,29566649⟩,⟨13299,31684310⟩,⟨13792,31889060⟩,⟨22165,36254107⟩,⟨31524,42632443⟩,⟨41868,50819638⟩,⟨53196,60591178⟩,⟨65510,71771840⟩,⟨78809,84236326⟩,⟨93094,97901223⟩,⟨108363,112707514⟩,⟨124617,128617005⟩,⟨141857,145603350⟩,⟨160082,163682676⟩,⟨179292,183024059⟩,⟨199486,203356841⟩,⟨220667,224683933⟩,⟨242832,247002233⟩,⟨265982,270312687⟩]⟩,⟨0,[]⟩⟩
private def fs1 : Aster71.Step14.Sheet := ⟨1500488,620642,181844,310321,0,17999990,22121,39783424372139483462402204,1638355,0,⟨66355741,[⟨1,66356230⟩,⟨2,66356720⟩,⟨3,67198601⟩,⟨13344,68217715⟩,⟨28550,72509951⟩,⟨31032,73494217⟩,⟨45617,80634477⟩,⟨64547,92644911⟩,⟨85338,108244668⟩,⟨107992,127037980⟩,⟨132507,148671024⟩,⟨158884,172877538⟩,⟨187124,199467900⟩,⟨217225,228306598⟩,⟨249188,259300617⟩,⟨283013,292383137⟩,⟨318700,327505898⟩,⟨356249,364633471⟩,⟨395659,403738435⟩,⟨436932,444802757⟩,⟨480067,487810071⟩,⟨525063,532825227⟩,⟨571922,580010085⟩,⟨620642,629069244⟩]⟩,⟨0,[]⟩⟩
private theorem fork12_2_4_10_0 : cover ⟨12,6,2,1,2,2⟩ 4 10 1572852 1772758 :=
  walked (xs:=[
    (fs0,⟨1572852,1655000,94955,587940,11542,3834783399999067263199,9,7773546693643606539,1779282946441664427,326191000480956⟩),
    (fs0,⟨1655001,1686016,94955,590229,11571,3867997472896048582174,9,7300703976495272868,807259389735000531,306349730459015⟩),
    (fs0,⟨1686017,1696881,94955,591042,11582,3879684278600080285767,9,7106939486066176695,491275216777821303,298219048869049⟩),
    (fs0,⟨1696882,1698999,94955,591179,11582,3881957710146231880176,9,7137516477980021283,435721115864235994,299502110510942⟩),
    (fs1,⟨1699000,1722746,223422,1361490,26054,112654222987726423940042,10,210458330529849540502,66423341502066160518,12042522270003293⟩),
    (fs1,⟨1722747,1748274,223422,1365532,26085,113432410843225423563262,10,210501702098750383981,45938039297734496943,12045004011082672⟩),
    (fs1,⟨1748275,1772757,223422,1369409,26114,114182665808955275377251,10,210662292387474723581,26298231194992486302,12054193061111912⟩)]) (by decide +kernel)

private def fs2 : Aster71.Step14.Sheet := ⟨650000,277588,277588,277588,0,7800000,6825,1534815389337751920162150,725878,90077,⟨29072397,[⟨1,29072886⟩,⟨2,29073376⟩,⟨3,29441667⟩,⟨6683,30047638⟩,⟨13879,32317639⟩,⟨14393,32536365⟩,⟨23132,37188625⟩,⟨32899,43947812⟩,⟨43694,52583947⟩,⟨55518,62859122⟩,⟨68369,74587823⟩,⟨82248,87643817⟩,⟨97156,101942825⟩,⟨113091,117425626⟩,⟨130055,134055050⟩,⟨148047,151802898⟩,⟨167067,170791557⟩,⟨187115,190976787⟩,⟨208191,212197727⟩,⟨230295,234454265⟩,⟨253428,257747328⟩,⟨277588,282074841⟩]⟩,⟨0,[]⟩⟩
private def fs3 : Aster71.Step14.Sheet := ⟨650000,293150,293150,293150,0,7800000,6825,1796291821492030737403535,754673,90729,⟨29639101,[⟨1,29639590⟩,⟨2,29640079⟩,⟨3,30015625⟩,⟨7057,30684253⟩,⟨14657,33163856⟩,⟨15200,33402067⟩,⟨24429,38444861⟩,⟨34744,45718990⟩,⟨46144,54958736⟩,⟨58630,65906591⟩,⟨72202,78370443⟩,⟨86859,92219137⟩,⟨102602,107367342⟩,⟨119431,123757560⟩,⟨137346,141350751⟩,⟨156347,160119836⟩,⟨176433,180323690⟩,⟨197605,201640760⟩,⟨219862,224050941⟩,⟨243206,247556138⟩,⟨267635,272154254⟩,⟨293150,297846235⟩]⟩,⟨0,[]⟩⟩
private theorem fork12_2_4_10_7 : cover ⟨12,6,2,1,2,2⟩ 4 10 1772758 2013730 :=
  walked (xs:=[
    (fs1,⟨1772758,1794079,223422,1372800,26140,114839411026323644602414,10,210623411998852749984,9161906307307883865,12051968307429472⟩),
    (fs1,⟨1794080,1815691,223422,1376229,26165,115499813062983607509786,11,110827571650888721,68258917163445428,6341604517988⟩),
    (fs2,⟨1815692,1850846,90077,600563,11537,4404849139204253833939,11,219764541147434062,105881735027011573,12575027912947⟩),
    (fs3,⟨1850847,1879138,90729,607136,11976,4957339405701859399574,11,231646554447618822,86605894120415594,13254922167642⟩),
    (fs3,⟨1879139,1913132,90729,609716,12003,5003660583362879368654,11,137803027724763748,33650676791278940,7885152495848⟩),
    (fs3,⟨1913133,1956085,90729,607215,11523,5059671388610827759495,11,10622838579330539948,853453076626894004,607843699226220⟩),
    (fs3,⟨1956086,2013729,90729,611414,11564,5137236285253868145253,12,233049719797371918,71043786080045250,889014128866⟩)]) (by decide +kernel)

private theorem fork12_2_4_10_14 : cover ⟨12,6,2,1,2,2⟩ 4 10 2013730 2076000 :=
  walked (xs:=[
    (fs3,⟨2013730,2075999,90729,616096,11618,5221453897916515647937,12,18408002740294156,1238908357036627,70220957720⟩)]) (by decide +kernel)

private def fs4 : Aster71.Step14.Sheet := ⟨1493606,615541,180734,307770,0,17999990,21106,38692336942472409157062104,1626669,0,⟨66120485,[⟨1,66120974⟩,⟨2,66121463⟩,⟨3,66960332⟩,⟨13234,67964764⟩,⟨28315,72201784⟩,⟨30777,73173989⟩,⟨45242,80228897⟩,⟨64016,92105329⟩,⟨84637,107544137⟩,⟨107104,126153387⟩,⟨131418,147585099⟩,⟨157578,171572973⟩,⟨185586,197929054⟩,⟨215439,226517229⟩,⟨247140,257246562⟩,⟨280687,290048364⟩,⟨316080,324874380⟩,⟨353321,361691159⟩,⟨392407,400469302⟩,⟨433341,441191760⟩,⟨476121,483841162⟩,⟨520748,528646905⟩,⟨567221,575442899⟩,⟨615541,624099117⟩]⟩,⟨0,[]⟩⟩
private theorem fork12_2_4_11_0 : cover ⟨12,6,2,1,2,2⟩ 4 11 1572852 1700380 :=
  walked (xs:=[
    (fs0,⟨1572852,1655000,94955,587940,11542,3834783399999067263199,9,7773546693643606539,1779282946441664427,326191000480956⟩),
    (fs0,⟨1655001,1686016,94955,590229,11571,3867997472896048582174,9,7300703976495272868,807259389735000531,306349730459015⟩),
    (fs0,⟨1686017,1696881,94955,591042,11582,3879684278600080285767,9,7106939486066176695,491275216777821303,298219048869049⟩),
    (fs0,⟨1696882,1698999,94955,591179,11582,3881957710146231880176,9,7137516477980021283,435721115864235994,299502110510942⟩),
    (fs4,⟨1699000,1699337,221676,1341032,24831,109155367358829054015920,11,402179468196749978914,497162885919562585513,23012893764309882⟩),
    (fs4,⟨1699338,1699785,221676,1341095,24831,109168500433272024702972,11,402293338511900695503,496616136153490632513,23019409476007502⟩),
    (fs4,⟨1699786,1700379,221676,1341187,24832,109185658070534600603979,11,402245899287020523332,495646113076775971614,23016694981785995⟩)]) (by decide +kernel)

private theorem fork12_2_4_11_7 : cover ⟨12,6,2,1,2,2⟩ 4 11 1700380 1714464 :=
  walked (xs:=[
    (fs4,⟨1700380,1701163,221676,1341306,24833,109208443404425949042712,11,402247115832803052495,494444602537873439035,23016764593094047⟩),
    (fs4,⟨1701164,1702198,221676,1341460,24834,109238533128044841599609,11,402311479700575872733,492935308116709773508,23020447523150018⟩),
    (fs4,⟨1702199,1703561,221676,1341669,24836,109278068884585793736072,11,402261531236449989494,490782576739826341971,23017589449107170⟩),
    (fs4,⟨1703562,1705344,221676,1341937,24838,109329920941146633810263,11,402318151751408588910,488115247834136958639,23020829300961033⟩),
    (fs4,⟨1705345,1707662,221676,1342290,24841,109397481150364562905434,11,402314207178048866991,484553011445332980251,23020603590662892⟩),
    (fs4,⟨1707663,1710651,221676,1342746,24845,109484531825063143937296,11,402282149104908811104,479927526829598566030,23018769213003663⟩),
    (fs4,⟨1710652,1714463,221676,1343326,24850,109595484293300991528820,11,402259597023417307677,474051113314999715588,23017478772549666⟩)]) (by decide +kernel)

private theorem fork12_2_4_11_14 : cover ⟨12,6,2,1,2,2⟩ 4 11 1714464 1784045 :=
  walked (xs:=[
    (fs4,⟨1714464,1719273,221676,1344056,24856,109735792238292717589980,11,402293881422887810909,466709949205197212851,23019440541623372⟩),
    (fs4,⟨1719274,1725238,221676,1344967,24864,109909943275783474008196,11,402226016376143728921,457478697534991292391,23015557272499680⟩),
    (fs4,⟨1725239,1732559,221676,1346078,24873,110124047548039246566869,11,402304347366655519879,446332474737878894092,23020039407729465⟩),
    (fs4,⟨1732560,1741320,221676,1347410,24884,110380554300620316876052,11,402351406975523813546,432937874101257145441,23022732180148534⟩),
    (fs4,⟨1741321,1751492,221676,1348961,24897,110679149967102395478949,11,402363086959573182290,417337506654006760653,23023400514196769⟩),
    (fs4,⟨1751493,1763930,221676,1350860,24913,111042986862035543274998,11,201890419604109248129,199824875073705267860,11552262474295192⟩),
    (fs4,⟨1763931,1784044,221676,1353927,24938,111621391006527971423022,11,202024354781476332511,184456349442431630072,11559926306618290⟩)]) (by decide +kernel)

private theorem fork12_2_4_11_21 : cover ⟨12,6,2,1,2,2⟩ 4 11 1784045 2076000 :=
  walked (xs:=[
    (fs4,⟨1784045,1813981,221676,1358510,24976,112486878267024492595015,11,201897335863789647271,161283580782211509035,11552658225848560⟩),
    (fs2,⟨1813982,1849473,90077,600475,11537,4403225064599797192449,11,205588772030067491,136397528239049178,11763883897595⟩),
    (fs3,⟨1849474,1878051,90729,607063,11976,4955829407518160752173,11,217253846830778749,120452466401032311,12431364831779⟩),
    (fs3,⟨1878052,1912300,90729,609660,12003,5002503158966481243959,11,126850573470284969,53757033950656500,7258448036401⟩),
    (fs3,⟨1912301,1971266,90729,608196,11523,5078595259806161940041,11,11053330976961912398,2197898599644152243,632476671807971⟩),
    (fs3,⟨1971267,2033034,90729,612666,11564,5163239073062349875293,12,513518783459585248,118726144515680476,1958918699111⟩),
    (fs3,⟨2033035,2075999,90729,616096,11618,5221453897916515647937,12,18408002740294156,1238908357036627,70220957720⟩)]) (by decide +kernel)

private def fs5 : Aster71.Step14.Sheet := ⟨1511273,629583,629583,629583,0,17879628,22323,43017861212135826879398824,1795472,216108,⟨69284360,[⟨1,69284849⟩,⟨2,69285338⟩,⟨3,70164051⟩,⟨13536,71158743⟩,⟨28961,75388148⟩,⟨31479,76360755⟩,⟨46274,83436189⟩,⟨65477,95398378⟩,⟨86568,111011080⟩,⟨109547,129889580⟩,⟨134416,151682012⟩,⟨161173,176112621⟩,⟨189819,202983993⟩,⟨220354,232155828⟩,⟨252778,263528876⟩,⟨287090,297031266⟩,⟨323291,332612611⟩,⟨361381,370235137⟩,⟨401359,409869625⟩,⟨443226,451495663⟩,⟨486982,495096796⟩,⟨532627,540768770⟩,⟨580161,588633019⟩,⟨629583,638398801⟩]⟩,⟨0,[]⟩⟩
private def fs6 : Aster71.Step14.Sheet := ⟨650000,293150,293150,293150,0,7624500,6825,1854120602064004443588265,818488,90729,⟨30539602,[⟨1,30540091⟩,⟨2,30540580⟩,⟨3,30927419⟩,⟨7057,31571350⟩,⟨14657,33980507⟩,⟨15200,34212605⟩,⟨24429,39144655⟩,⟨34744,46303315⟩,⟨46144,55441617⟩,⟨58630,66307050⟩,⟨72202,78705765⟩,⟨86859,92503159⟩,⟨102602,107610671⟩,⟨119431,123968244⟩,⟨137346,141534926⟩,⟨156347,160282220⟩,⟨176433,180487304⟩,⟨197605,201803964⟩,⟨219862,224213803⟩,⟨243206,247718711⟩,⟨267635,272316580⟩,⟨293150,298008348⟩]⟩,⟨0,[]⟩⟩
private theorem fork13_2_2_10_0 : cover ⟨13,6,2,1,2,2⟩ 2 10 1703923 1976114 :=
  walked (xs:=[
    (fs5,⟨1703923,1748117,216108,1375610,26301,119087137838821108923718,10,220681556899540251511,48291769071739679443,12627499975178161⟩),
    (fs5,⟨1748118,1778537,216108,1380475,26338,120067447209800574747466,10,220307744184005512481,22644776027824510703,12606110240021068⟩),
    (fs5,⟨1778538,1803450,216108,1384466,26368,120875129984804268883360,10,220006471105992206812,1705372426175598771,12588871256217511⟩),
    (fs5,⟨1803451,1843543,216108,1390904,26416,122152225701427504438829,0,0,0,0⟩),
    (fs6,⟨1843544,1875929,90729,606758,11961,4952222987728040671419,0,0,0,0⟩),
    (fs6,⟨1875930,1923619,90729,610377,11999,5017141515420541011480,0,0,0,0⟩),
    (fs6,⟨1923620,1976113,90729,608656,11536,5086178606633827028054,0,0,0,0⟩)]) (by decide +kernel)

private theorem fork13_2_2_10_7 : cover ⟨13,6,2,1,2,2⟩ 2 10 1976114 2128000 :=
  walked (xs:=[
    (fs6,⟨1976114,2061352,90729,614892,11597,5200646865604301328390,0,0,0,0⟩),
    (fs6,⟨2061353,2127999,90729,613982,11167,5289843036788954150118,0,0,0,0⟩)]) (by decide +kernel)

private def fs7 : Aster71.Step14.Sheet := ⟨1526080,634038,634038,634038,0,17999990,21615,44370210973217466943221374,1809520,216084,⟨69788293,[⟨1,69788782⟩,⟨2,69789271⟩,⟨3,70674387⟩,⟨13632,71675898⟩,⟨29166,75934402⟩,⟨31701,76913395⟩,⟨46602,84038391⟩,⟨65940,96083209⟩,⟨87180,111804719⟩,⟨110323,130816687⟩,⟨135367,152761421⟩,⟨162314,177364639⟩,⟨191162,204424786⟩,⟨221913,233802387⟩,⟨254566,265396524⟩,⟨289121,299135772⟩,⟨325579,334969379⟩,⟨363938,372857317⟩,⟨404199,412772128⟩,⟨446363,454693247⟩,⟨490428,498602103⟩,⟨536396,544776075⟩,⟨584266,592978494⟩,⟨634038,643096566⟩]⟩,⟨0,[]⟩⟩
private theorem fork13_2_2_11_0 : cover ⟨13,6,2,1,2,2⟩ 2 11 1703923 1755613 :=
  walked (xs:=[
    (fs7,⟨1703923,1719045,216084,1373598,25432,122221372937004692366567,11,451386262475646988452,524055690100386558511,25828529118098087⟩),
    (fs7,⟨1719046,1721827,216084,1374034,25436,122311857514856343291761,11,451283310023001652325,519146924541803334363,25822638131504154⟩),
    (fs7,⟨1721828,1725570,216084,1374618,25441,122433892716742551705477,11,451227620479587872465,512640046640288617528,25819451550269387⟩),
    (fs7,⟨1725571,1730580,216084,1375392,25447,122597138304915432539012,11,451297952624578092672,504094910064346162687,25823475987887083⟩),
    (fs7,⟨1730581,1737081,216084,1376410,25456,122809467426493187914453,11,451127298525368433037,492716628906619115567,25813711082002741⟩),
    (fs7,⟨1737082,1745384,216084,1377706,25467,123081039546884554148754,11,451010319745993776387,478303821456696463721,25807017502555492⟩),
    (fs7,⟨1745385,1755612,216084,1379308,25481,123416159896901906574285,11,450760889689536700051,460452083744293737562,25792745000240519⟩)]) (by decide +kernel)

private theorem fork13_2_2_11_7 : cover ⟨13,6,2,1,2,2⟩ 2 11 1755613 2102805 :=
  walked (xs:=[
    (fs7,⟨1755613,1772613,216084,1381962,25503,123965236708465536126950,11,227502778059313475450,217639614787813469161,13017813380774316⟩),
    (fs7,⟨1772614,1804195,216084,1386915,25545,124981768236205990172545,11,227186881404867940511,189966899274073936295,12999737629215314⟩),
    (fs7,⟨1804196,1853208,216084,1394629,25610,126573371366997980709970,11,226777308573002083986,147223928383589884418,12976301683788419⟩),
    (fs6,⟨1853209,1892873,90729,608308,11999,4975304967770038159754,0,0,0,0⟩),
    (fs6,⟨1892874,1944245,90729,611765,11999,5045276202067468025579,11,464119303413730432,140127756146570291,26557119564843⟩),
    (fs6,⟨1944246,2013533,90729,611077,11536,5135954032438479249561,11,11436801625187254951,430127819910893045,654419038306461⟩),
    (fs6,⟨2013534,2102804,90729,617588,11597,5257143244739105419829,0,0,0,0⟩)]) (by decide +kernel)

private theorem fork13_2_2_11_14 : cover ⟨13,6,2,1,2,2⟩ 2 11 2102805 2128000 :=
  walked (xs:=[
    (fs6,⟨2102805,2127999,90729,613982,11167,5289843036788954150118,0,0,0,0⟩)]) (by decide +kernel)

private def fs8 : Aster71.Step14.Sheet := ⟨1525523,599295,171743,239718,0,17999990,20599,37409822221483187143929347,1737489,0,⟨68396503,[⟨1,68396992⟩,⟨2,68397481⟩,⟨3,69264779⟩,⟨12885,70166555⟩,⟨27568,74047830⟩,⟨29964,74942993⟩,⟨44048,81480553⟩,⟨62327,92601256⟩,⟨82403,107203226⟩,⟨104277,124945196⟩,⟨127949,145496973⟩,⟨153420,168595987⟩,⟨180687,194045222⟩,⟨209753,221708282⟩,⟨240617,251484982⟩,⟨273279,283304007⟩,⟨307738,317112504⟩,⟨343995,352873175⟩,⟨382051,390558359⟩,⟨421904,430144311⟩,⟨463555,471615264⟩,⟨507004,515215273⟩,⟨552250,560775130⟩,⟨599295,608146944⟩]⟩,⟨0,[]⟩⟩
private def fs9 : Aster71.Step14.Sheet := ⟨650000,258700,74246,103674,0,7624500,6825,1279956714169595094283912,747244,0,⟨29190841,[⟨1,29191330⟩,⟨2,29191819⟩,⟨3,29561390⟩,⟨6228,30074821⟩,⟨12935,32042147⟩,⟨13414,32232947⟩,⟨21558,36327759⟩,⟨30661,42367652⟩,⟨40721,50180800⟩,⟨51740,59561407⟩,⟨63717,70336135⟩,⟨76652,82379866⟩,⟨90545,95606169⟩,⟨105396,109955842⟩,⟨121206,125388954⟩,⟨137973,141874827⟩,⟨155699,159394889⟩,⟨174383,178175973⟩,⟨194025,197952578⟩,⟨214625,218694339⟩,⟨236184,240402173⟩,⟨258700,263073996⟩]⟩,⟨0,[]⟩⟩
private theorem fork13_3_2_11_0 : cover ⟨13,6,3,1,2,2⟩ 2 11 1703923 1874911 :=
  walked (xs:=[
    (fs8,⟨1703923,1725390,183564,1362284,24244,107532130723530372791492,11,350988866166412633783,398999725705426398058,20083744020447501⟩),
    (fs8,⟨1725391,1735562,183564,1363777,24255,107810641677339091445908,11,350950101483371789828,385337706413112267555,20081525887491520⟩),
    (fs8,⟨1735563,1747394,183564,1365517,24268,108135263186974355696684,11,350858467603170980785,369400922170791566294,20076282554807910⟩),
    (fs8,⟨1747395,1760588,183564,1367455,24282,108498277111344977879225,11,350842892884673780143,351726210104613525835,20075391362266948⟩),
    (fs8,⟨1760589,1783552,183564,1370849,24308,109117470996464160059040,11,176577642367019812743,161553885441993835023,10103853742619695⟩),
    (fs8,⟨1783553,1819207,183564,1376117,24347,110083794691966337287695,11,176485515093929006613,137465266797843529568,10098582177768460⟩),
    (fs9,⟨1819208,1874910,75669,592796,10672,3779070204106361721243,11,3310758976990001284,1875259835897176249,189443148250008⟩)]) (by decide +kernel)

private def fs10 : Aster71.Step14.Sheet := ⟨650000,260650,72981,104455,0,7624500,6825,1300090785961160032806265,751277,0,⟨29268865,[⟨1,29269354⟩,⟨2,29269843⟩,⟨3,29640413⟩,⟨6275,30160960⟩,⟨13032,32152359⟩,⟨13515,32345586⟩,⟨21721,36487219⟩,⟨30892,42589461⟩,⟨41028,50477469⟩,⟨52130,59942050⟩,⟨64197,70808502⟩,⟨77230,82952087⟩,⟨91228,96285254⟩,⟨106191,110748722⟩,⟨122119,126301567⟩,⟨139013,142916059⟩,⟨156873,160571690⟩,⟨175697,179512948⟩,⟨195488,199439592⟩,⟨216243,220337435⟩,⟨237964,242208400⟩,⟨260650,265051411⟩]⟩,⟨0,[]⟩⟩
private theorem fork13_3_2_11_7 : cover ⟨13,6,3,1,2,2⟩ 2 11 1874911 2128000 :=
  walked (xs:=[
    (fs9,⟨1874911,1916315,75669,597674,10890,3819635474684142440737,11,211847008395239897,86532371970890435,12121983054843⟩),
    (fs10,⟨1916316,1978111,76240,598166,10601,3925110424935610176101,11,6491326249120500985,1121268249078466053,371436667391997⟩),
    (fs10,⟨1978112,2029252,76240,601544,10630,3975183678521314186566,0,0,0,0⟩),
    (fs10,⟨2029253,2079910,76240,604898,10658,4024237933967470225413,0,0,0,0⟩),
    (fs10,⟨2079911,2121433,76240,607380,10658,4064773495411939940191,0,0,0,0⟩),
    (fs10,⟨2121434,2127999,76240,603345,10295,4070038559250125122865,0,0,0,0⟩)]) (by decide +kernel)

private def fs11 : Aster71.Step14.Sheet := ⟨1537738,599432,170357,239773,0,17999990,21442,37650352173090753806912224,1741761,0,⟨68479842,[⟨1,68480331⟩,⟨2,68480820⟩,⟨3,69349186⟩,⟨12888,70249986⟩,⟨27574,74128198⟩,⟨29971,75022926⟩,⟨44058,81556597⟩,⟨62341,92672523⟩,⟨82422,107271029⟩,⟨104301,125010747⟩,⟨127979,145562415⟩,⟨153455,168661568⟩,⟨180729,194113728⟩,⟨209801,221779533⟩,⟨240672,251560528⟩,⟨273341,283384323⟩,⟨307808,317198946⟩,⟨344074,352967035⟩,⟨382138,390658896⟩,⟨422000,430252714⟩,⟨463661,471732696⟩,⟨507119,515158023⟩,⟨552377,560730133⟩,⟨599432,608112164⟩]⟩,⟨0,[]⟩⟩
private def fs12 : Aster71.Step14.Sheet := ⟨650000,256100,73500,102632,0,7624500,6825,1243278092278518381105798,741867,0,⟨29086487,[⟨1,29086976⟩,⟨2,29087465⟩,⟨3,29455700⟩,⟨6165,29959635⟩,⟨12805,31894805⟩,⟨13279,32082509⟩,⟨21342,36115992⟩,⟨30353,42072092⟩,⟨40312,49785755⟩,⟨51220,59054136⟩,⟨63076,69705636⟩,⟨75881,81616812⟩,⟨89635,94701561⟩,⟨104337,108899817⟩,⟨119988,124171641⟩,⟨136587,140487318⟩,⟨154134,157826279⟩,⟨172630,176392335⟩,⟨192075,195970565⟩,⟨212468,216503882⟩,⟨233810,237993200⟩,⟨256100,260437444⟩]⟩,⟨0,[]⟩⟩
private theorem fork13_3_2_10_0 : cover ⟨13,6,3,1,2,2⟩ 2 10 1703923 1894457 :=
  walked (xs:=[
    (fs11,⟨1703923,1748518,178800,1384618,25258,109856142769312708047229,10,177364167692979742024,38541307252742378328,10148859082773957⟩),
    (fs11,⟨1748519,1773903,178800,1388479,25284,110571316681711618388869,10,177078362599669976976,21331625414028084575,10132505184154700⟩),
    (fs11,⟨1773904,1791971,178800,1391227,25302,111082620992929690597060,10,176950710605272085242,9120105937911343169,10125200878444982⟩),
    (fs11,⟨1791972,1803620,178800,1393004,25314,111413120446591554520759,10,176781149663117239642,1255670550051591111,10115498523509059⟩),
    (fs11,⟨1803621,1817478,178800,1395107,25327,111799177460110743991707,0,0,0,0⟩),
    (fs12,⟨1817479,1847997,74909,592375,10784,3679200180184676356091,0,0,0,0⟩),
    (fs9,⟨1847998,1894456,75669,596339,10890,3798824406225743952929,0,0,0,0⟩)]) (by decide +kernel)

private def fs13 : Aster71.Step14.Sheet := ⟨650000,260650,74806,104455,0,7624500,6825,1307950341746300850697697,751277,0,⟨29268865,[⟨1,29269354⟩,⟨2,29269843⟩,⟨3,29640413⟩,⟨6275,30160960⟩,⟨13032,32152359⟩,⟨13515,32345586⟩,⟨21721,36487219⟩,⟨30892,42589461⟩,⟨41028,50477469⟩,⟨52130,59942050⟩,⟨64197,70808502⟩,⟨77230,82952087⟩,⟨91228,96285254⟩,⟨106191,110748722⟩,⟨122119,126301567⟩,⟨139013,142916059⟩,⟨156873,160571690⟩,⟨175697,179512948⟩,⟨195488,199439592⟩,⟨216243,220337435⟩,⟨237964,242208400⟩,⟨260650,265051411⟩]⟩,⟨0,[]⟩⟩
private theorem fork13_3_2_10_7 : cover ⟨13,6,3,1,2,2⟩ 2 10 1894457 2128000 :=
  walked (xs:=[
    (fs13,⟨1894457,1914705,76240,593989,10564,3876640082331128668015,0,0,0,0⟩),
    (fs13,⟨1914706,1942977,76240,595664,10564,3903527094184292456164,0,0,0,0⟩),
    (fs10,⟨1942978,1984910,76240,598570,10601,3932741971270137584264,0,0,0,0⟩),
    (fs10,⟨1984911,2035928,76240,601942,10630,3981635055937628826386,0,0,0,0⟩),
    (fs10,⟨2035929,2085732,76240,605246,10658,4029900818673779347451,0,0,0,0⟩),
    (fs10,⟨2085733,2123089,76240,603061,10295,4065379385149732629217,0,0,0,0⟩),
    (fs10,⟨2123090,2127999,76240,603345,10295,4070038559250125122865,0,0,0,0⟩)]) (by decide +kernel)

private def fs14 : Aster71.Step14.Sheet := ⟨1531744,633685,186347,316842,0,17999990,22991,44726352522640459464095431,1810640,0,⟨69809713,[⟨1,69810202⟩,⟨2,69810691⟩,⟨3,70696081⟩,⟨5015,70751405⟩,⟨10311,71207068⟩,⟨15889,72118188⟩,⟨21748,73532724⟩,⟨27888,75489344⟩,⟨31684,76926311⟩,⟨34309,78015614⟩,⟨41011,81127306⟩,⟨47995,84829420⟩,⟨55260,89116102⟩,⟨62806,93974220⟩,⟨70633,99385306⟩,⟨78742,105328531⟩,⟨87132,111780363⟩,⟨95803,118718047⟩,⟨104755,126119859⟩,⟨113988,133965651⟩,⟨123503,142237993⟩,⟨133299,150919634⟩,⟨143376,159996019⟩,⟨153734,169454322⟩,⟨164374,179284220⟩,⟨175295,189474951⟩,⟨186496,200016957⟩,⟨197980,210905542⟩,⟨209744,222131286⟩,⟨221790,233690327⟩,⟨234117,245576651⟩,⟨246725,257785813⟩,⟨259614,270313896⟩,⟨272785,283158421⟩,⟨286236,296314380⟩,⟨299969,309781020⟩,⟨313983,323554956⟩,⟨328279,337635029⟩,⟨342855,352017354⟩,⟨357713,366702191⟩,⟨372852,381687020⟩,⟨388273,396971449⟩,⟨403974,412552256⟩,⟨419957,428430301⟩,⟨436221,444603580⟩,⟨452766,461071172⟩,⟨469592,477832245⟩,⟨486700,494887036⟩,⟨504089,512233860⟩,⟨521759,529872085⟩,⟨539710,547837844⟩,⟨557943,566197513⟩,⟨576456,584839193⟩,⟨595251,603764893⟩,⟨614328,622974611⟩,⟨633685,642466330⟩]⟩,⟨0,[]⟩⟩
private theorem fork13_2_3_11_0 : cover ⟨13,6,2,1,2,2⟩ 3 11 1703923 1717483 :=
  walked (xs:=[
    (fs14,⟨1703923,1717039,228824,1378603,25546,122257529743553173142740,11,450605429046447915247,526597309130349953383,25783849470888973⟩),
    (fs14,⟨1717040,1717068,228824,1378617,25547,122258476880240431783737,11,450399084756459936479,526306340175391516044,25772042355907056⟩),
    (fs14,⟨1717069,1717108,228824,1378622,25547,122259622102815632051728,11,450408867185683075101,526249044330977458855,25772602110997186⟩),
    (fs14,⟨1717109,1717163,228824,1378630,25547,122261439078087047896270,11,450424119585590380471,526172362200072313771,25773474860320495⟩),
    (fs14,⟨1717164,1717238,228824,1378641,25547,122263936417351563047002,11,450444841826199010386,526067696016151931097,25774660596439305⟩),
    (fs14,⟨1717239,1717341,228824,1378656,25547,122267343087098198421949,11,450473689084081795192,525924388953675527573,25776311249775799⟩),
    (fs14,⟨1717342,1717482,228824,1378676,25547,122271891772173254153482,11,450511818639790782407,525726587067025750145,25778493040454338⟩)]) (by decide +kernel)

private theorem fork13_2_3_11_7 : cover ⟨13,6,2,1,2,2⟩ 3 11 1717483 1721389 :=
  walked (xs:=[
    (fs14,⟨1717483,1717675,228824,1378704,25547,122278252565297553710064,11,450565198805210336184,525457156689195588482,25781547478020306⟩),
    (fs14,⟨1717676,1717932,228824,1378750,25548,122286481647992438891142,11,450419833283231036391,524846047495635041717,25773229596132148⟩),
    (fs14,⟨1717933,1718283,228824,1378801,25548,122298067252357900730568,11,450517294337558288493,524356388694908416152,25778806362393854⟩),
    (fs14,⟨1718284,1718755,228824,1378878,25549,122313342116051653423859,11,450431228110732144711,523445198203922685120,25773881613391809⟩),
    (fs14,⟨1718756,1719389,228824,1378979,25550,122334065067766029984898,11,450390857893998816208,522309005631825722212,25771571611061029⟩),
    (fs14,⟨1719390,1720243,228824,1379111,25551,122361845212598680558676,11,450409243451697726334,520863005611948829805,25772623641111244⟩),
    (fs14,⟨1720244,1721388,228824,1379285,25552,122399177231673825033632,11,450508045016980391340,519009520062668404030,25778277112025093⟩)]) (by decide +kernel)

private theorem fork13_2_3_11_14 : cover ⟨13,6,2,1,2,2⟩ 3 11 1721389 1748018 :=
  walked (xs:=[
    (fs14,⟨1721389,1722920,228824,1379524,25554,122449064499329694975450,11,450497070711585487421,516364119838148172669,25777649157233362⟩),
    (fs14,⟨1722921,1724947,228824,1379845,25557,122515362191264632431206,11,450409159688871016130,512780615476017419467,25772618848163854⟩),
    (fs14,⟨1724948,1727615,228824,1380257,25560,122602401015137476425166,11,450494043721169893534,508292300299516554259,25777475951452440⟩),
    (fs14,⟨1727616,1731086,228824,1380804,25565,122715713486919232591809,11,450368262556187864441,502187138957019996274,25770278695460579⟩),
    (fs14,⟨1731087,1735518,228824,1381500,25571,122860755495437209614106,11,450290621596323317305,494487619023971476157,25765836044101142⟩),
    (fs14,⟨1735519,1741123,228824,1382374,25578,123044211045186060935470,11,450314506065328612839,484885503053872078771,25767202724380224⟩),
    (fs14,⟨1741124,1748017,228824,1383453,25587,123270052323460836382896,11,450256152492742330648,472981597872501065453,25763863706173458⟩)]) (by decide +kernel)

private def fs15 : Aster71.Step14.Sheet := ⟨1530618,634720,634720,634720,0,17999990,22914,44637573858364602740849872,1812412,231658,⟨69843589,[⟨1,69844078⟩,⟨2,69844567⟩,⟨3,70730391⟩,⟨5023,70786007⟩,⟨10328,71243117⟩,⟨15915,72156891⟩,⟨21783,73575270⟩,⟨27933,75537213⟩,⟨31736,76978335⟩,⟨34365,78070403⟩,⟨41078,81190168⟩,⟨48073,84901324⟩,⟨55350,89198443⟩,⟨62909,94068369⟩,⟨70749,99491876⟩,⟨78871,105447972⟩,⟨87274,111912991⟩,⟨95959,118864891⟩,⟨104926,126281945⟩,⟨114174,134143140⟩,⟨123705,142431868⟩,⟨133517,151129988⟩,⟨143610,160222909⟩,⟨153985,169698698⟩,⟨164642,179546113⟩,⟨175581,189755315⟩,⟨186801,200316754⟩,⟨198303,211223842⟩,⟨210087,222470000⟩,⟨222152,234048505⟩,⟨234499,245955258⟩,⟨247128,258185818⟩,⟨260038,270735302⟩,⟨273230,283601228⟩,⟨286704,296780543⟩,⟨300459,310269561⟩,⟨314496,324066855⟩,⟨328815,338170285⟩,⟨343415,352576953⟩,⟨358298,367287120⟩,⟨373461,382296288⟩,⟨388907,397606046⟩,⟨404634,413213172⟩,⟨420643,429117535⟩,⟨436933,445317130⟩,⟨453506,461813028⟩,⟨470359,478601410⟩,⟨487495,495684506⟩,⟨504912,513059633⟩,⟨522611,530727159⟩,⟨540592,548744937⟩,⟨558854,567133804⟩,⟨577398,585806696⟩,⟨596224,604763608⟩,⟨615331,624003532⟩,⟨634720,643527471⟩]⟩,⟨0,[]⟩⟩
private def fs16 : Aster71.Step14.Sheet := ⟨650000,272802,272802,272802,0,7624500,6825,1505538530417259160629296,776407,93980,⟨29750395,[⟨1,29750884⟩,⟨2,29751373⟩,⟨3,30128108⟩,⟨6567,30693613⟩,⟨13640,32838627⟩,⟨14145,33045990⟩,⟨22734,37480056⟩,⟨32332,43974541⟩,⟨42941,52329376⟩,⟨54560,62317180⟩,⟨67190,73757028⟩,⟨80830,86519141⟩,⟨95481,100516648⟩,⟨111142,115688988⟩,⟨127813,131995199⟩,⟨145494,149406640⟩,⟨164186,168010720⟩,⟨183889,187848147⟩,⟨204602,208703222⟩,⟨226325,230575821⟩,⟨249058,253465852⟩,⟨272802,277374252⟩]⟩,⟨0,[]⟩⟩
private def fs17 : Aster71.Step14.Sheet := ⟨650000,283332,283332,283332,0,7624500,6825,1680898500367250360811826,798184,93357,⟨30161410,[⟨1,30161899⟩,⟨2,30162388⟩,⟨3,30544385⟩,⟨6821,31150108⟩,⟨14166,33430458⟩,⟨14691,33650668⟩,⟨23611,38340964⟩,⟨33580,45178210⟩,⟨44599,53938658⟩,⟨56666,64380014⟩,⟨69784,76316642⟩,⟨83950,89614385⟩,⟨99166,104186368⟩,⟨115432,119972755⟩,⟨132746,136930633⟩,⟨151110,155033388⟩,⟨170524,174467525⟩,⟨190987,195070247⟩,⟨212499,216729893⟩,⟨235061,239447346⟩,⟨258672,263221505⟩,⟨283332,288052303⟩]⟩,⟨0,[]⟩⟩
private def fs18 : Aster71.Step14.Sheet := ⟨650000,293150,293150,293150,0,7624500,6825,1857067141696678986375685,818488,90729,⟨30539602,[⟨1,30540091⟩,⟨2,30540580⟩,⟨3,30927419⟩,⟨7057,31571350⟩,⟨14657,33980507⟩,⟨15200,34212605⟩,⟨24429,39144655⟩,⟨34744,46303315⟩,⟨46144,55441617⟩,⟨58630,66307050⟩,⟨72202,78705765⟩,⟨86859,92503159⟩,⟨102602,107610671⟩,⟨119431,123968244⟩,⟨137346,141534926⟩,⟨156347,160282220⟩,⟨176433,180487304⟩,⟨197605,201803964⟩,⟨219862,224213803⟩,⟨243206,247718711⟩,⟨267635,272316580⟩,⟨293150,298008348⟩]⟩,⟨0,[]⟩⟩
private theorem fork13_2_3_11_21 : cover ⟨13,6,2,1,2,2⟩ 3 11 1748018 1997612 :=
  walked (xs:=[
    (fs15,⟨1748018,1756319,231658,1383058,25512,124444196544837198537644,11,451061857903710789606,459543012908621794557,25809966539595268⟩),
    (fs15,⟨1756320,1769658,231658,1385140,25529,124878170220611102790223,11,227088605070280509624,219803238368616313281,12994114212242919⟩),
    (fs15,⟨1769659,1794679,231658,1389063,25562,125687589629112874291418,11,226821768168581690420,197895382168353363651,12978845682253744⟩),
    (fs16,⟨1794680,1829332,93980,597476,11376,4228079067348449651675,11,405491014440298240,300176949547898393,23202381960314⟩),
    (fs17,⟨1829333,1875304,93357,604107,11719,4621320764364897897510,0,0,0,0⟩),
    (fs17,⟨1875305,1929821,93357,607690,11719,4689048161747109754104,11,461035428487854391,164564308468006222,26380658826134⟩),
    (fs18,⟨1929822,1997611,90729,610001,11532,5115054351135203858765,11,10814865918080580654,1063606484352247046,618831591687045⟩)]) (by decide +kernel)

private theorem fork13_2_3_11_28 : cover ⟨13,6,2,1,2,2⟩ 3 11 1997612 2128000 :=
  walked (xs:=[
    (fs18,⟨1997612,2081041,90729,616089,11590,5228602142115489894695,12,368626482348036091,17719506469984446,1406198434251⟩),
    (fs18,⟨2081042,2127999,90729,613884,11159,5291004699505297189417,13,4341344998183470,2384225522436064,16560916894⟩)]) (by decide +kernel)

private def fs19 : Aster71.Step14.Sheet := ⟨1473718,609569,179255,304784,0,17376152,21740,38341272853616403450707454,1741820,0,⟨67274148,[⟨1,67274637⟩,⟨2,67275126⟩,⟨3,68128308⟩,⟨10794,68732564⟩,⟨22859,71418189⟩,⟨30478,74110099⟩,⟨36193,76579912⟩,⟨50797,84385037⟩,⟨66672,94785691⟩,⟨83816,107601417⟩,⟨102230,122614477⟩,⟨121914,139622933⟩,⟨142868,158461571⟩,⟨165092,179002793⟩,⟨188585,201149488⟩,⟨213349,224831571⟩,⟨239383,249994101⟩,⟨266686,276595283⟩,⟨295260,304605914⟩,⟨325103,334000006⟩,⟨356217,364760797⟩,⟨388600,396871548⟩,⟨422254,430322492⟩,⟨457177,465102200⟩,⟨493370,501204009⟩,⟨530833,538820549⟩,⟨569566,577822738⟩,⟨609569,618104024⟩]⟩,⟨0,[]⟩⟩
private def fs20 : Aster71.Step14.Sheet := ⟨1524123,632194,632194,632194,0,17999990,22429,43965927379865714384763569,1805068,230917,⟨69703083,[⟨1,69703572⟩,⟨2,69704061⟩,⟨3,70588086⟩,⟨11195,71215701⟩,⟨23707,74003674⟩,⟨31609,76798089⟩,⟨37537,79362119⟩,⟨52683,87462910⟩,⟨69146,98255083⟩,⟨86927,111552964⟩,⟨106024,127128241⟩,⟨126439,144772966⟩,⟨148170,164314093⟩,⟨171219,185621158⟩,⟨195585,208593628⟩,⟨221268,233156940⟩,⟨248268,259255158⟩,⟨276585,286846009⟩,⟨306219,315897235⟩,⟨337170,346383955⟩,⟨369438,378286774⟩,⟨403024,411591401⟩,⟨437926,446283688⟩,⟨474146,482355847⟩,⟨511682,519797961⟩,⟨550536,558834689⟩,⟨590706,599283856⟩,⟨632194,641060463⟩]⟩,⟨0,[]⟩⟩
private theorem fork13_2_3_10_0 : cover ⟨13,6,2,1,2,2⟩ 3 10 1703923 1764412 :=
  walked (xs:=[
    (fs19,⟨1703923,1722380,220126,1337095,25584,104868308737324230106929,10,194867138361254243810,43606190503729000839,11150387098002677⟩),
    (fs19,⟨1722381,1728668,220126,1338067,25591,105046310122297071022692,10,194899758998343026920,38938465416031720538,11152253665829260⟩),
    (fs19,⟨1728669,1735639,220126,1339147,25599,105243828092189586584215,10,194886327178797898708,33753315073287133015,11151485090949892⟩),
    (fs20,⟨1735640,1743110,230917,1385501,26419,121988696461812608046973,10,224311093317549823036,32456756899368218756,12835183714917173⟩),
    (fs20,⟨1743111,1750627,230917,1386705,26428,122235357641765432269968,10,224257125724939008808,26018357169335537009,12832095664497701⟩),
    (fs20,⟨1750628,1757813,230917,1387861,26437,122471610130390112334135,10,224117270017059403013,19858535568070433857,12824093056701245⟩),
    (fs20,⟨1757814,1764411,230917,1388921,26445,122688975891793636308855,10,224042213606671854523,14212883042445956957,12819798294449150⟩)]) (by decide +kernel)

private theorem fork13_2_3_10_7 : cover ⟨13,6,2,1,2,2⟩ 3 10 1764412 1933824 :=
  walked (xs:=[
    (fs20,⟨1764412,1770181,230917,1389848,26452,122879206553194846457910,10,223971850304236472224,9278618981567413667,12815772073988141⟩),
    (fs16,⟨1770182,1776150,93980,594083,11376,4169307343215411708363,10,7662864644062792796,142971309563106992,438472632068413⟩),
    (fs16,⟨1776151,1783752,93980,594568,11376,4177790935063997610040,0,0,0,0⟩),
    (fs16,⟨1783753,1804269,93980,595877,11376,4200402742992356201524,11,174480970138439023,115065561960689250,9983881195361⟩),
    (fs17,⟨1804270,1833284,93357,600934,11680,4569346640956382280062,11,154302870045174843,84679868661647580,8829281046592⟩),
    (fs17,⟨1833285,1882258,93357,604564,11719,4629894669432725008874,0,0,0,0⟩),
    (fs17,⟨1882259,1933823,93357,607953,11719,4694140696853324254376,11,503821312734093758,83263590742413115,28828886760756⟩)]) (by decide +kernel)

private theorem fork13_2_3_10_14 : cover ⟨13,6,2,1,2,2⟩ 3 10 1933824 2128000 :=
  walked (xs:=[
    (fs18,⟨1933824,1987669,90729,609358,11532,5102664433973910211881,12,278905289009714099,112748833435922364,1063939243354⟩),
    (fs18,⟨1987670,2069887,90729,615364,11590,5213408217124200671437,12,215139202411211109,19495512974847106,820690927167⟩),
    (fs18,⟨2069888,2127999,90729,613884,11159,5291004699505297189417,13,4341344998183470,2384225522436064,16560916894⟩)]) (by decide +kernel)

private def fs21 : Aster71.Step14.Sheet := ⟨1526080,599514,171727,239806,0,17999990,20600,37447092374075365013437755,1738124,0,⟨68408897,[⟨1,68409386⟩,⟨2,68409875⟩,⟨3,69277332⟩,⟨10616,69843402⟩,⟨22482,72393311⟩,⟨29975,74958742⟩,⟨35596,77318459⟩,⟨49960,84803857⟩,⟨65572,94827226⟩,⟨82433,107234337⟩,⟨100543,121822231⟩,⟨119903,138396975⟩,⟨140511,156793638⟩,⟨162368,176884951⟩,⟨185475,198574214⟩,⟨209830,221785868⟩,⟨235434,246465235⟩,⟨262287,272570098⟩,⟨290390,300069118⟩,⟨319741,328935341⟩,⟨350341,359150221⟩,⟨382190,390698349⟩,⟨415288,423567448⟩,⟨449636,457748637⟩,⟨485232,493293933⟩,⟨522077,530394256⟩,⟨560171,568752608⟩,⟨599514,608368948⟩]⟩,⟨0,[]⟩⟩
private def fs22 : Aster71.Step14.Sheet := ⟨650000,257074,73780,103022,0,7624500,6825,1256934124510234399273953,743881,0,⟨29125617,[⟨1,29126106⟩,⟨2,29126595⟩,⟨3,29495332⟩,⟨6189,30002892⟩,⟨12853,31949741⟩,⟨13330,32139049⟩,⟨21423,36195360⟩,⟨30468,42182508⟩,⟨40465,49933531⟩,⟨51415,59244306⟩,⟨63316,69941678⟩,⟨76170,81902794⟩,⟨89976,95040509⟩,⟨104734,109295669⟩,⟨120444,124627366⟩,⟨137106,141006866⟩,⟨154720,158413615⟩,⟨173287,177060813⟩,⟨192806,196713560⟩,⟨213276,217324414⟩,⟨234699,238895298⟩,⟨257074,261425136⟩]⟩,⟨0,[]⟩⟩
private theorem fork13_3_3_11_0 : cover ⟨13,6,3,1,2,2⟩ 3 11 1703923 1835589 :=
  walked (xs:=[
    (fs21,⟨1703923,1724237,196859,1362526,24243,107654117064202111542392,11,350411559502432299492,399884682018089807718,20050710268159808⟩),
    (fs21,⟨1724238,1732911,196859,1363806,24253,107891964585991439321761,11,350264307394661872642,388126854996905423839,20042284434966767⟩),
    (fs21,⟨1732912,1743038,196859,1365293,24264,108169806979837033805754,11,350212811251374155858,374540567343016624799,20039337802011919⟩),
    (fs21,⟨1743039,1754411,196859,1366962,24276,108482709565168643523421,11,350217205712401822163,359351250494871347531,20039589255088911⟩),
    (fs21,⟨1754412,1770463,196859,1369331,24294,108919439992036898099013,11,175955685938263376022,169770415072170324073,10068265110297969⟩),
    (fs22,⟨1770464,1799789,77122,587481,10593,3662377934131661245549,11,3134389867794488332,2673564825471691034,179351226871176⟩),
    (fs22,⟨1799790,1835588,77122,591899,10810,3696085785036448390840,11,68253869133554890,48898123316795892,3905517719282⟩)]) (by decide +kernel)

private def fs23 : Aster71.Step14.Sheet := ⟨650000,260650,73711,104455,0,7624500,6825,1303361993384705277180671,751277,0,⟨29268865,[⟨1,29269354⟩,⟨2,29269843⟩,⟨3,29640413⟩,⟨6275,30160960⟩,⟨13032,32152359⟩,⟨13515,32345586⟩,⟨21721,36487219⟩,⟨30892,42589461⟩,⟨41028,50477469⟩,⟨52130,59942050⟩,⟨64197,70808502⟩,⟨77230,82952087⟩,⟨91228,96285254⟩,⟨106191,110748722⟩,⟨122119,126301567⟩,⟨139013,142916059⟩,⟨156873,160571690⟩,⟨175697,179512948⟩,⟨195488,199439592⟩,⟨216243,220337435⟩,⟨237964,242208400⟩,⟨260650,265051411⟩]⟩,⟨0,[]⟩⟩
private theorem fork13_3_3_11_7 : cover ⟨13,6,3,1,2,2⟩ 3 11 1835589 2128000 :=
  walked (xs:=[
    (fs9,⟨1835589,1880346,75669,595434,10886,3785865356276054724994,0,0,0,0⟩),
    (fs9,⟨1880347,1917036,75669,597674,10886,3820778788789918502368,11,180744921100476481,73331095995186907,10342307344464⟩),
    (fs13,⟨1917037,1974631,76240,597494,10560,3932881047821423297348,11,7089077830542538274,1318628403072680316,405640287239602⟩),
    (fs23,⟨1974632,2024149,76240,601112,10619,3975216640491319097717,0,0,0,0⟩),
    (fs23,⟨2024150,2071837,76240,603952,10619,4021377688543194148077,12,364035873093799214,30280312396279494,1388686649681⟩),
    (fs23,⟨2071838,2113525,76240,606774,10647,4062055142444054156136,0,0,0,0⟩),
    (fs23,⟨2113526,2127999,76240,603211,10284,4075062961734615253014,13,3317142045357271,1821742968917656,12653892691⟩)]) (by decide +kernel)

private def fs24 : Aster71.Step14.Sheet := ⟨1541957,601020,172003,240408,0,17999990,21481,38089888889851341272734778,1746422,0,⟨68570654,[⟨1,68571143⟩,⟨2,68571632⟩,⟨3,69441160⟩,⟨10643,70008828⟩,⟨22538,72565400⟩,⟨30051,75138083⟩,⟨35686,77504052⟩,⟨50085,85008612⟩,⟨65737,95058616⟩,⟨82640,107497560⟩,⟨100796,122123333⟩,⟨120204,138739874⟩,⟨140864,157183541⟩,⟨162776,177325902⟩,⟨185941,199070018⟩,⟨210357,222340152⟩,⟨236026,247082465⟩,⟨262946,273252712⟩,⟨291119,300820438⟩,⟨320544,329759621⟩,⟨351221,360050689⟩,⟨383150,391678200⟩,⟨416332,424630841⟩,⟨450765,458896725⟩,⟨486451,494469810⟩,⟨523388,531543741⟩,⟨561578,569998904⟩,⟨601020,609715062⟩]⟩,⟨0,[]⟩⟩
private theorem fork13_3_3_10_0 : cover ⟨13,6,3,1,2,2⟩ 3 10 1703923 1764335 :=
  walked (xs:=[
    (fs24,⟨1703923,1726996,194792,1384909,25282,110535726805562376235274,10,179099020453385885076,36924005738842926631,10248128153994707⟩),
    (fs24,⟨1726997,1736346,194792,1386335,25292,110800504031897449788550,10,178923569224801277427,30506091791162464502,10238088754165723⟩),
    (fs24,⟨1736347,1744521,194792,1387575,25300,111032354755745720304997,10,178916308898379168507,24925321964144925055,10237673314955474⟩),
    (fs24,⟨1744522,1751355,194792,1388615,25307,111226412876937302678365,10,178846288296076564173,20253108651570621048,10233666703953356⟩),
    (fs24,⟨1751356,1756850,194792,1389445,25312,111382562822457605483617,10,178909911185227456825,16510046621253347046,10237307234872482⟩),
    (fs24,⟨1756851,1761109,194792,1390101,25317,111503962887400879852061,10,178741032258204686395,13590493221170562016,10227643905155451⟩),
    (fs24,⟨1761110,1764334,194792,1390589,25320,111595746853357488896848,10,178764060224579592106,11393017403305249196,10228961575960899⟩)]) (by decide +kernel)

private def fs25 : Aster71.Step14.Sheet := ⟨650000,255450,73314,102371,0,7624500,6825,1234223911465671930698900,740523,0,⟨29060344,[⟨1,29060833⟩,⟨2,29061322⟩,⟨3,29429223⟩,⟨6150,29930934⟩,⟨12772,31857756⟩,⟨13246,32045184⟩,⟨21288,36063064⟩,⟨30276,41998238⟩,⟨40210,49687244⟩,⟨51090,58927366⟩,⟨62916,69548285⟩,⟨75689,81426796⟩,⟨89408,94475926⟩,⟨104072,108635601⟩,⟨119683,123866852⟩,⟨136240,140139974⟩,⟨153743,157434397⟩,⟨172192,175946678⟩,⟨191588,195475567⟩,⟨211929,215956520⟩,⟨233216,237390454⟩,⟨255450,259778307⟩]⟩,⟨0,[]⟩⟩
private theorem fork13_3_3_10_7 : cover ⟨13,6,3,1,2,2⟩ 3 10 1764335 1821816 :=
  walked (xs:=[
    (fs24,⟨1764335,1766764,194792,1390954,25322,111664907328748736942430,10,178831176708265314489,9739580954986205653,10232802011962814⟩),
    (fs24,⟨1766765,1768539,194792,1391227,25324,111715638945613240166652,10,178776734495126323029,8526102961189534341,10229686803538875⟩),
    (fs24,⟨1768540,1769845,194792,1391422,25325,111752743346530922869851,10,178826583629532376387,7637567254319169944,10232539193889564⟩),
    (fs24,⟨1769846,1770785,194792,1391566,25326,111779620976930811639178,10,178808859549163878868,6995634702820681540,10231525013875802⟩),
    (fs25,⟨1770786,1778078,78550,587696,10740,3597006453737004698161,10,5895675525444163589,66638513877453066,337353259588862⟩),
    (fs22,⟨1778079,1789975,77122,586898,10593,3653963496788359033483,11,3066278839057623078,2189325243321435429,175453882544954⟩),
    (fs22,⟨1789976,1821815,77122,591064,10810,3683363549928143598947,0,0,0,0⟩)]) (by decide +kernel)

private theorem fork13_3_3_10_14 : cover ⟨13,6,3,1,2,2⟩ 3 10 1821816 2122569 :=
  walked (xs:=[
    (fs22,⟨1821816,1859060,77122,593322,10810,3717888098149545319046,11,224648424632569116,101195655331274248,12854485967593⟩),
    (fs9,⟨1859061,1900738,75669,596679,10886,3805240732311747187775,11,69881280350336858,20368533588441996,3998638936063⟩),
    (fs13,⟨1900739,1943191,76240,595632,10560,3903311289410729916027,11,6607235157003869086,855822257065072535,378069028301461⟩),
    (fs23,⟨1943192,1984909,76240,598456,10591,3937599386959170865399,12,137048205909527357,56845331471102287,522797416342⟩),
    (fs23,⟨1984910,2034778,76240,601745,10619,3985467289206205725658,12,75024142538074610,16846546655125518,286194391396⟩),
    (fs23,⟨2034779,2083330,76240,604971,10647,4032556297885407336665,0,0,0,0⟩),
    (fs23,⟨2083331,2122568,76240,607314,10647,4070909787301125029781,0,0,0,0⟩)]) (by decide +kernel)

private theorem fork13_3_3_10_21 : cover ⟨13,6,3,1,2,2⟩ 3 10 2122569 2128000 :=
  walked (xs:=[
    (fs23,⟨2122569,2127999,76240,603211,10284,4075062961734615253014,13,3317142045357271,1821742968917656,12653892691⟩)]) (by decide +kernel)

end Tens
open Tens
theorem fork12_2_4 : Forked 12 2 4 1572852 2076000 :=
  ⟨by decide, by decide, by decide,
    (cover_join fork12_2_4_10_0 (cover_join fork12_2_4_10_7 fork12_2_4_10_14)),
    (cover_join (cover_join fork12_2_4_11_0 fork12_2_4_11_7) (cover_join fork12_2_4_11_14 fork12_2_4_11_21))⟩

theorem fork13_2_2 : Forked 13 2 2 1703923 2128000 :=
  ⟨by decide, by decide, by decide,
    (cover_join fork13_2_2_10_0 fork13_2_2_10_7),
    (cover_join fork13_2_2_11_0 (cover_join fork13_2_2_11_7 fork13_2_2_11_14))⟩

theorem fork13_3_2 : Forked 13 3 2 1703923 2128000 :=
  ⟨by decide, by decide, by decide,
    (cover_join fork13_3_2_10_0 fork13_3_2_10_7),
    (cover_join fork13_3_2_11_0 fork13_3_2_11_7)⟩

theorem fork13_2_3 : Forked 13 2 3 1703923 2128000 :=
  ⟨by decide, by decide, by decide,
    (cover_join fork13_2_3_10_0 (cover_join fork13_2_3_10_7 fork13_2_3_10_14)),
    (cover_join (cover_join fork13_2_3_11_0 fork13_2_3_11_7) (cover_join fork13_2_3_11_14 (cover_join fork13_2_3_11_21 fork13_2_3_11_28)))⟩

theorem fork13_3_3 : Forked 13 3 3 1703923 2128000 :=
  ⟨by decide, by decide, by decide,
    (cover_join (cover_join fork13_3_3_10_0 fork13_3_3_10_7) (cover_join fork13_3_3_10_14 fork13_3_3_10_21)),
    (cover_join fork13_3_3_11_0 fork13_3_3_11_7)⟩

end Aster71.Swell
end
