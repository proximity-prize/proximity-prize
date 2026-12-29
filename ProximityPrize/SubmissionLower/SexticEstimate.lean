import ProximityPrize.SubmissionLower.SexticSection
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B d₀ w₀ i j n : ℕ} {F Q J D N : R} {G : Root F}
structure Tray where
  x : ℕ
  y : ℕ
  a : ℕ
  b : ℕ
  A : ℕ
  B : ℕ
  capD : ℕ
  capW : ℕ
def tray (F : R) (A B d₀ w₀ : ℕ) : Tray :=
  ⟨planeX F,planeY F,planeA F,planeB F,A,B,d₀,w₀⟩
def allowed (q : Tray) (i j : ℕ) (e : Vector5) : Prop :=
  e 0 + e 1 + e 2 + q.x*i + j ≤ q.capD ∧
  e 1 + 2*e 2 + q.y*i + 2*j ≤ q.capW ∧
  e 3 + q.a*i < q.A ∧ e 4 + q.b*i < q.B
def bin (q : Tray) (i j : ℕ) : System :=
  restrictSupport Ω {e | allowed q i j e}
variable {q : Tray} {e : Vector5}
theorem mem_bin : Q ∈ bin q i j ↔ ∀ e ∈ Q.support, allowed q i j e := by
  rw [bin,mem_restrictSupport_iff]
  exact ⟨fun h e he => h he,fun h _ he => h _ he⟩
instance bin_finite (q : Tray) (i j : ℕ) : Module.Finite Ω (bin q i j) := by
  have := (box_good slots Ω q.capD q.capW ![q.A,q.B]).2
  apply Submodule.finiteDimensional_of_le (S₂:=boxSpace slots Ω q.capD q.capW ![q.A,q.B])
  intro Q hQ
  rw [boxSpace,mem_restrictSupport_iff]
  intro e he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_bin.mp hQ _ he
  refine ⟨show e 0 + e 1 + e 2 ≤ q.capD by omega,show e 1 + 2*e 2 ≤ q.capW by omega,?_⟩
  intro k;fin_cases k
  · exact (Nat.le_add_right (e 3) _).trans h₃.le
  exact (Nat.le_add_right (e 4) _).trans h₄.le
theorem mem_bin_weight (hn : Q ≠ 0) :
    Q ∈ bin q i j ↔ wt (jetF slots) Q + q.x*i + j ≤ q.capD ∧
      wt (idxF slots) Q + q.y*i + 2*j ≤ q.capW ∧
      degreeOf 3 Q + q.a*i < q.A ∧ degreeOf 4 Q + q.b*i < q.B := by
  rw [mem_bin]
  constructor
  · intro h
    have he := support_nonempty.mpr hn
    obtain ⟨u,hu,eu⟩ := exists_mem_eq_sup _ he (jetF slots)
    obtain ⟨v,hv,ev⟩ := exists_mem_eq_sup _ he (idxF slots)
    obtain ⟨s,hs,es⟩ := exists_mem_eq_sup _ he (fun e : Vector5 => e 3)
    obtain ⟨t,ht,et⟩ := exists_mem_eq_sup _ he (fun e : Vector5 => e 4)
    rw [wt,eu,wt,ev,degreeOf_eq_sup,es,degreeOf_eq_sup,et]
    exact ⟨(h u hu).1,(h v hv).2.1,(h s hs).2.2.1,(h t ht).2.2.2⟩
  rintro ⟨hx,hy,ha,hb⟩ e he
  exact ⟨le_trans (Nat.add_le_add_right (Nat.add_le_add_right (le_sup (f:=jetF slots) he) _) _) hx,
    le_trans (Nat.add_le_add_right (Nat.add_le_add_right (le_sup (f:=idxF slots) he) _) _) hy,
    lt_of_le_of_lt (Nat.add_le_add_right (monomial_le_degreeOf 3 he) _) ha,
    lt_of_le_of_lt (Nat.add_le_add_right (monomial_le_degreeOf 4 he) _) hb⟩
theorem mul_bin (p : PlaneLaw P F d) :
    F*Q ∈ bin (tray F A B d₀ w₀) i j ↔ Q ∈ bin (tray F A B d₀ w₀) (i+1) j := by
  by_cases h : Q = 0
  · simp [h]
  rw [mem_bin_weight (mul_ne_zero p.prime.ne_zero h),mem_bin_weight h,wt,wt,
    sup_weight_mul_field _ (jetF_add slots) p.prime.ne_zero h,
    sup_weight_mul_field _ (idxF_add slots) p.prime.ne_zero h,
    degreeOf_mul_eq p.prime.ne_zero h,degreeOf_mul_eq p.prime.ne_zero h]
  simp only [tray,planeX,planeA,planeB,wt,Nat.mul_succ]
  have hi := p.index
  unfold wt at hi
  omega
end Iris71.Geo.Radial.Sextic
end
end

/- SexticSplit -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B d₀ w₀ i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
def fringe (q : Tray) (i j : ℕ) : System :=
  bin q i 0 ⊓ restrictSupport Ω {e | e 2 < j}
instance fringe_finite (q : Tray) (i j : ℕ) : Module.Finite Ω (fringe q i j) :=
  Submodule.finiteDimensional_of_le (show fringe q i j ≤ bin q i 0 from inf_le_left)
theorem low_degree (hn : Q ≠ 0) (h : Q ∈ fringe q i j) : degreeOf 2 Q < j := by
  rw [degreeOf_eq_sup]
  obtain ⟨u,hu,eu⟩ := exists_mem_eq_sup _ (support_nonempty.mpr hn) (fun e : Vector5 => e 2)
  rw [eu]
  exact (mem_restrictSupport_iff Ω).mp h.2 hu
theorem cut_disjoint (q : Tray) (i j : ℕ) (U : System) :
    fringe q i j ⊓ times (MvPolynomial.X 2 ^ j) U = ⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨h,Q,hQ,rfl⟩
  by_cases hn : MvPolynomial.X 2 ^ j * Q = 0
  · exact hn
  have he := low_degree hn h
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    degreeOf_pow_eq _ _ _ (X_ne_zero _), degreeOf_X,ite_eq_left rfl,mul_one] at he
  omega
theorem allowed_step :
    allowed q i 0 (e + Finsupp.single 2 j) ↔ allowed q i j e := by
  simp [allowed]
  omega
theorem mono_bin (h : allowed q i j e) (c : Ω) : monomial e c ∈ bin q i j := by
  intro d hd
  have := support_monomial_subset hd
  rwa [mem_singleton.mp this]
theorem split_jet (q : Tray) (i j : ℕ) :
    fringe q i j ⊔ times (MvPolynomial.X 2 ^ j) (bin q i j) = bin q i 0 := by
  apply le_antisymm
  · refine sup_le inf_le_left ?_
    rintro _ ⟨Q,hQ,rfl⟩
    rw [LinearMap.mulLeft_apply,as_sum Q,Finset.mul_sum]
    apply Submodule.sum_mem
    intro e he
    rw [mul_comm,← monomial_add_single]
    exact mono_bin (allowed_step.mpr (mem_bin.mp hQ e he)) _
  intro Q hQ
  rw [as_sum Q]
  apply Submodule.sum_mem
  intro e he
  have ha := mem_bin.mp hQ e he
  by_cases hl : e 2 < j
  · refine Submodule.mem_sup_left ⟨mono_bin ha _,(mem_restrictSupport_iff Ω).mpr ?_⟩
    intro d hd
    rwa [mem_singleton.mp (support_monomial_subset hd)]
  apply Submodule.mem_sup_right
  let e' := e - Finsupp.single 2 j
  have hd : e' + Finsupp.single 2 j = e := tsub_add_cancel_of_le
    (Finsupp.single_le_iff.mpr (le_of_not_gt hl))
  have h' : allowed q i j e' := allowed_step.mp (by rwa [hd])
  refine ⟨_,mono_bin h' (Q.coeff e),?_⟩
  rw [LinearMap.mulLeft_apply,mul_comm,← monomial_add_single,hd]
end Iris71.Geo.Radial.Sextic
end
end

/- SexticRank -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B d₀ w₀ i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
theorem success_le (p : PlaneLaw P F d) (hu : U ≤ bin (tray F A B d₀ w₀) 0 0) (i : ℕ) :
    successive U F i ≤ bin (tray F A B d₀ w₀) i 0 := by
  induction i with
  | zero => rwa [success_zero]
  | succ i ih => exact fun _ h => (mul_bin p).mp (ih (success_step.mp h))
end Iris71.Geo.Radial.Sextic
end
end

/- IrisRadialMass -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
def ShelfBox (q : Tray) (i j : ℕ) :=
  Shelf (q.capD+1-q.x*i-j) (q.capW+1-q.y*i-2*j) × Fin (q.A-q.a*i) × Fin (q.B-q.b*i)
instance (q : Tray) (i j : ℕ) : Fintype (ShelfBox q i j) := by
  unfold ShelfBox; infer_instance
def toShelf (q : Tray) (i j : ℕ) (e : ↥({e | allowed q i j e} : Set Vector5)) : ShelfBox q i j := by
  have h : allowed q i j e.val := e.property
  unfold allowed at h
  refine ⟨⟨⟨e.val 2,by omega⟩,⟨e.val 1,by dsimp only;omega⟩,⟨e.val 0,by dsimp only;omega⟩⟩,
    ⟨e.val 3,?_⟩,⟨e.val 4,?_⟩⟩
  · omega
  omega
def ofShelf (q : Tray) (i j : ℕ) (z : ShelfBox q i j) : ↥({e | allowed q i j e} : Set Vector5) := by
  rcases z with ⟨⟨⟨w,hw⟩,⟨v,hv⟩,⟨u,hu⟩⟩,⟨a,ha⟩,⟨b,hb⟩⟩
  refine ⟨Finsupp.equivFunOnFinite.symm ![u,v,w,a,b],?_⟩
  change u+v+w+q.x*i+j ≤ q.capD ∧ v+2*w+q.y*i+2*j ≤ q.capW ∧
    a+q.a*i < q.A ∧ b+q.b*i < q.B
  dsimp only at hv hu
  omega
def shelfEquiv (q : Tray) (i j : ℕ) :
    ↥({e | allowed q i j e} : Set Vector5) ≃ ShelfBox q i j where
  toFun := toShelf q i j
  invFun := ofShelf q i j
  left_inv := by
    intro e
    apply Subtype.ext
    ext k
    fin_cases k <;> rfl
  right_inv := by
    rintro ⟨⟨⟨w,hw⟩,⟨v,hv⟩,⟨u,hu⟩⟩,⟨a,ha⟩,⟨b,hb⟩⟩
    rfl
theorem bin_six (q : Tray) (i j : ℕ) :
    6*finrank Ω (bin q i j) = jets6 (q.capD+1-q.x*i-j) (q.capW+1-q.y*i-2*j) * (q.A-q.a*i)*(q.B-q.b*i) := by
  let := Fintype.ofEquiv _ (shelfEquiv q i j).symm
  rw [bin,finrank_eq_card_basis (basisRestrictSupport Ω _),
    Fintype.card_congr (shelfEquiv q i j)]
  unfold ShelfBox
  rw [Fintype.card_prod,shelf_card,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,jets6_formula]
  ring
end Iris71.Geo.Radial.Sextic
end
end

section
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Module
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω

lemma take_left (S T U : System) (hd : S ⊓ T = ⊥) (hu : U ≤ S ⊔ T) :
    ∃ Q : U →ₗ[Ω] R, ∀ v, Q v ∈ S ∧ (v:R) - Q v ∈ T := by
  have pick (v : U) : ∃ q : R, q ∈ S ∧ (v:R) - q ∈ T := by
    obtain ⟨q,hq,r,hr,he⟩ := Submodule.mem_sup.mp (hu v.property)
    exact ⟨q,hq,by rw [←he,add_sub_cancel_left];exact hr⟩
  choose q hq hr using pick
  have unique (v : U) (r : R) (h : r ∈ S) (h' : (v:R)-r ∈ T) : q v = r := by
    have hm : q v-r ∈ S ⊓ T :=
      ⟨S.sub_mem (hq v) h,by have ha := T.sub_mem h' (hr v); rw [sub_sub_sub_cancel_left] at ha; exact ha⟩
    rw [hd,Submodule.mem_bot] at hm
    exact sub_eq_zero.mp hm
  have add (x y : U) : q (x+y) = q x+q y := by
    apply unique _ _ (S.add_mem (hq x) (hq y))
    rw [Submodule.coe_add,add_sub_add_comm]
    exact T.add_mem (hr x) (hr y)
  have smul (c : Ω) (x : U) : q (c • x) = c • q x := by
    apply unique _ _ (S.smul_mem c (hq x))
    rw [Submodule.coe_smul_of_tower,←smul_sub]
    exact T.smul_mem c (hr x)
  exact ⟨⟨⟨q,add⟩,smul⟩,fun v => ⟨hq v,hr v⟩⟩

variable {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
variable {L T den num : V₃} {a b d w A B k i : ℕ}

theorem Data.project_kernel (g : Data F H G a b L T den num)
    (law : Law F (jetH H) (topH H) (botH H) G)
    {Q : R} (hq : Dims Q d w A B) (hk : degreeOf 2 Q ≤ k)
    (hz : project L T (min w (d+k)) Q = 0) : F ∣ Q := by
  have hp := project_eq (j:=0) (δ:=k) hq (by simpa using hk) g.lead g.root
  simp only [clearing,Nat.add_zero,hz,Polynomial.map_zero] at hp
  have hl : inject F L ≠ 0 := inject_ne g.lead
  have hc := (map_ne_zero_iff Polynomial.C Polynomial.C_injective).mpr
    (pow_ne_zero (min w (d+k)) hl)
  have he := (mul_eq_zero.mp hp.symm).resolve_left hc
  have eq := congrArg (fun f : Polynomial (Root F) =>
    f.comp (Polynomial.C (inject F L^2)*Polynomial.X)) he
  have hm : Polynomial.C ((inject F L^2)⁻¹) *
      (Polynomial.C (inject F L^2)*Polynomial.X) = Polynomial.X := by
    rw [←mul_assoc,←map_mul,inv_mul_cancel₀ (pow_ne_zero _ hl),map_one,one_mul]
  simp only [Polynomial.comp_assoc,Polynomial.mul_comp,Polynomial.C_comp,Polynomial.X_comp,
    hm,Polynomial.comp_X,Polynomial.zero_comp] at eq
  exact vertical_dvd law.prime law.free law.balance.positive eq

lemma vertical_sub {v q : R} {V : System} (law : Law F (jetH H) (topH H) (botH H) G)
    (h : v-q ∈ times F V) : vertical F v = vertical F q := by
  obtain ⟨r,_,hr⟩ := h
  change F*r = v-q at hr
  have hzero : residue F F = 0 := AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)
  rw [←sub_eq_zero,←map_sub,←hr,map_mul,vertical_free _ law.free,hzero,map_zero,zero_mul]

end Iris71.Geo.Radial.Sextic
end
end

section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Module
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
variable {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
variable {L T den num : V₃} {a b d w A B k i j n d₀ w₀ : ℕ}
variable {U : System} {P : Ideal R}

theorem Data.kernel_bound (g : Data F H G a b L T den num)
    (law : Law F (jetH H) (topH H) (botH H) G)
    (S : System) [Module.Finite Ω S] [Module.Finite Ω (successive U F (i+1))]
    (hs : S ≤ successive U F i)
    (Q : S →ₗ[Ω] R) (hq : ∀ v, Dims (Q v) d w A B) (hk : ∀ v, degreeOf 2 (Q v) ≤ k)
    (he : ∀ v : S, vertical F (v:R) = vertical F (Q v)) :
    let φ := (project L T (min w (d+k))).comp Q
    finrank Ω S ≤ finrank Ω (successive U F (i+1)) + finrank Ω (LinearMap.range φ) := by
  let φ := (project L T (min w (d+k))).comp Q
  have hc : (LinearMap.ker φ).map S.subtype ≤ times F (successive U F (i+1)) := by
    rintro _ ⟨v,hv,rfl⟩
    have hz := g.project_kernel law (hq v) (hk v) (show φ v = 0 from hv)
    have hv₀ : vertical F (v:R) = 0 := by
      obtain ⟨r,hr⟩ := hz
      have hf : residue F F = 0 := AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)
      rw [he,hr,map_mul,vertical_free _ law.free,hf,map_zero,zero_mul]
    obtain ⟨q,hq'⟩ := vertical_dvd law.prime law.free law.balance.positive hv₀
    exact ⟨q,success_step.mpr (by rw [←hq'];exact hs v.property),hq'.symm⟩
  have hu := Submodule.finrank_mono hc
  rw [rank_times law.prime.ne_zero,←(Submodule.equivMapOfInjective S.subtype
    S.subtype_injective (LinearMap.ker φ)).finrank_eq] at hu
  change _ ≤ _ + finrank Ω (LinearMap.range φ)
  rw [←φ.finrank_range_add_finrank_ker,add_comm]
  exact Nat.add_le_add_right hu _

theorem step_bound (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d)
    (hu : U ≤ bin (tray F A B d₀ w₀) 0 0) (i j : ℕ) (M : ℚ)
    (hcost : ∀ (S : System) [Module.Finite Ω S], S ≤ successive U F i →
      ∀ Q : S →ₗ[Ω] R, (∀ v, Q v ∈ fringe (tray F A B d₀ w₀) i j) →
      (∀ v : S, vertical F (v:R) = vertical F (Q v)) →
      (finrank Ω S:ℚ) ≤ finrank Ω (successive U F (i+1)) + M) :
    let q := tray F A B d₀ w₀
    (finrank Ω (successive U F i):ℚ) - finrank Ω (successive U F (i+1)) ≤
      (finrank Ω (bin q i j):ℚ) - finrank Ω (bin q (i+1) j) + M := by
  let q := tray F A B d₀ w₀
  let V := times (MvPolynomial.X 2 ^ j) (bin q (i+1) j)
  let T := fringe q i j ⊔ times F V
  let B₀ := bin q i 0
  have hi := success_le l hu i
  have hu₀ := Submodule.finiteDimensional_of_le hi
  have hu₁ := Submodule.finiteDimensional_of_le (success_le l hu (i+1))
  have h₀ : times F V ≤ times (MvPolynomial.X 2 ^ j) (bin q i j) := by
    rintro _ ⟨_,⟨Q,hQ,rfl⟩,rfl⟩
    exact ⟨F*Q,(mul_bin l).mpr hQ,mul_left_comm ..⟩
  have h₁ : T ⊔ successive U F i ≤ B₀ := sup_le
    ((sup_le_sup_left h₀ _).trans_eq (split_jet q i j)) hi
  have h₂ := Submodule.finrank_mono h₁
  have h₄ := Submodule.finrank_sup_add_finrank_inf_eq T (successive U F i)
  have h₅ := Submodule.finrank_sup_add_finrank_inf_eq (fringe q i j) (times F V)
  have h₆ := Submodule.finrank_sup_add_finrank_inf_eq (fringe q i j)
    (times (MvPolynomial.X 2 ^ j) (bin q i j))
  have h₇ := le_antisymm ((inf_le_inf_left (fringe q i j) h₀).trans_eq
    (cut_disjoint _ _ _ _)) bot_le
  let S := T ⊓ successive U F i
  obtain ⟨Q,hQ⟩ := take_left _ _ S h₇ inf_le_left
  have h₃ := hcost S inf_le_right Q (fun v => (hQ v).1) (fun v => vertical_sub law (hQ v).2)
  rw [h₇,finrank_bot,add_zero,rank_times law.prime.ne_zero] at h₅
  have hw : (MvPolynomial.X 2 : R)^j ≠ 0 := pow_ne_zero _ (X_ne_zero _)
  rw [cut_disjoint,finrank_bot,add_zero,split_jet,rank_times hw] at h₆
  dsimp only [V] at h₅
  rw [rank_times hw] at h₅
  have hdim : finrank Ω (successive U F i) + finrank Ω (bin q (i+1) j) ≤
      finrank Ω S + finrank Ω (bin q i j) := by
    dsimp only [S,T,B₀,V,q] at *
    omega
  have hr := Nat.cast_le (α:=ℚ) |>.mpr hdim
  simp only [Nat.cast_add] at hr
  change (finrank Ω (successive U F i):ℚ) - finrank Ω (successive U F (i+1)) ≤
      (finrank Ω (bin q i j):ℚ) - finrank Ω (bin q (i+1) j) + M
  linarith only [hr,h₃]

end Iris71.Geo.Radial.Sextic
end
end

section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω

def Tray.depth (q : Tray) (i : ℕ) := q.capD - q.x*i
def Tray.room (q : Tray) (i : ℕ) := q.capW - q.y*i
def Tray.left (q : Tray) (i : ℕ) := q.A - q.a*i - 1
def Tray.right (q : Tray) (i : ℕ) := q.B - q.b*i - 1
def Tray.sizes (q : Tray) (i k j : ℕ) :=
  dims (q.depth i) (q.room i) (q.left i) (q.right i) q.a q.b k j
def strip (q : Tray) (i j : ℕ) : ℚ := (finrank Ω (bin q i j):ℚ) - finrank Ω (bin q (i+1) j)

/-- The numerical tests use only the tag and jet dimensions, the two lower
bounds on the tag orders, the common tangent weight and the point price. -/
structure Row (q : Tray) (i τ t c n p M : ℕ) (μ : ℚ) where
  k : ℕ
  m : ℕ → ℕ
  u : ℕ → ℚ
  s : ℕ → ℚ
  hd : k ≤ q.depth i
  hw : 2*k ≤ q.room i
  hx : ∀ j ≤ k, (j.factorial : Ω) ≠ 0
  ht : ∀ j ≤ k, t*i+c*j+τ*(m j-1) < n
  ha : ∀ j ≤ k, q.sizes i k j 1 < p
  hm : ∀ j ≤ k, 0 < m j
  hu : ∀ j ≤ k, 0 ≤ u j
  hl : ∀ j ≤ k, u j < 1
  hs : ∀ j ≤ k, μ*((1-(s j)^2)*(q.sizes i k j 0)) ≤ u j*m j
  cut : ∀ j ≤ k, let r := q.sizes i k j;
    JetVolume7111.Enhanced (r 0) ↑(r 1+p*r 2) (m j) (s j) (cost (u j)) M (u j)

variable {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
variable {L T den num : V₃} {d A B i τ t c n p M d₀ w₀ k : ℕ}
variable {μ : ℚ} {q : Tray} {U : System} {P : Ideal R}
variable {Δ : Finset K} {Z₅ : K → Fin 5 → Ω} {Y₂ : K → Fin 2 → Ω}

def Row.pay (r : Row q i τ t c n p M μ) :=
  charge (q.depth i) (q.room i) (q.left i) (q.right i) q.a q.b r.k p r.s

lemma fringe_size {v : R} (hv : v ∈ fringe q i (k+1)) :
    Dims v (q.depth i) (q.room i) (q.left i) (q.right i) ∧ degreeOf 2 v ≤ k := by
  constructor
  · intro e he
    obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_bin.mp hv.1 e he
    unfold Tray.depth Tray.room Tray.left Tray.right
    omega
  rw [degreeOf_le_iff]
  intro e he
  exact Nat.le_of_lt_succ ((mem_restrictSupport_iff Ω).mp hv.2 he)

theorem Data.step (g : Data F H G (planeA F) (planeB F) L T den num)
    (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d)
    (reg : ∀ z ∈ Δ, Regular F (jetH H) (botH H) (Z₅ z))
    (tag : ∀ z ∈ Δ, aeval (Z₅ z) (pderiv 3 F) ≠ 0)
    (ht : t ≤ c) (hc : c ≤ τ) (he : ∀ z ∈ Δ, Z₅ z 4 = Z₅ z 3^p)
    (hy : ∀ z ∈ Δ, Y₂ z = ![Z₅ z 3,Z₅ z 0]) (hi : Set.InjOn Y₂ (Δ:Set K))
    (hprice : PointPrice Y₂ Δ μ) (hμ : 0 ≤ μ)
    (hU : U ≤ bin (tray F A B d₀ w₀) 0 0)
    (hon : ∀ v ∈ U, ∀ z ∈ Δ, WOrd (jetWeights τ t c) (Z₅ z) v n)
    (r : Row (tray F A B d₀ w₀) i τ t c n p Δ.card μ) :
    (finrank Ω (successive U F i):ℚ) - finrank Ω (successive U F (i+1)) ≤
      strip (tray F A B d₀ w₀) i (r.k+1) + r.pay := by
  have hfin := Submodule.finiteDimensional_of_le (success_le l hU (i+1))
  refine step_bound law l hU i (r.k+1) r.pay ?_
  intro S inst hs Q hq hv
  have hd := fun v => (fringe_size (hq v)).1
  have hk := fun v => (fringe_size (hq v)).2
  have hproj := g.slice law reg tag ht hc r.ht r.hd r.hw r.hx Q hd hk
    (fun v => ⟨(v:R),hv v,hon _ (hs v.property)⟩) r.ha he hy hi hprice hμ r.hm r.hu r.hl r.hs r.cut
  have hker := Nat.cast_le (α:=ℚ) |>.mpr (g.kernel_bound law S hs Q hd hk hv)
  rw [Nat.cast_add] at hker
  exact hker.trans (add_le_add (le_refl _) hproj)

lemma empty_step (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d)
    (hU : U ≤ bin (tray F A B d₀ w₀) 0 0) (i : ℕ) :
    (finrank Ω (successive U F i):ℚ) - finrank Ω (successive U F (i+1)) ≤
      strip (tray F A B d₀ w₀) i 0 := by
  have hfin := Submodule.finiteDimensional_of_le (success_le l hU (i+1))
  rw [←add_zero (strip _ _ _)]
  refine step_bound law l hU i 0 0 ?_
  intro S inst hs Q hq hv
  have hsub : S ≤ times F (successive U F (i+1)) := by
    intro f hf
    let v : S := ⟨f,hf⟩
    have h₀ : Q v = 0 := by
      by_contra hn
      exact Nat.not_lt_zero _ (low_degree hn (hq v))
    have hh : vertical F f = 0 := (hv v).trans (by rw [h₀,map_zero])
    obtain ⟨u,hu⟩ := vertical_dvd law.prime law.free law.balance.positive hh
    exact ⟨u,success_step.mpr (by rw [←hu];exact hs hf),hu.symm⟩
  have h := Submodule.finrank_mono hsub
  rw [rank_times law.prime.ne_zero] at h
  rw [add_zero]
  exact_mod_cast h

end Iris71.Geo.Radial.Sextic
end
end

section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Module Finset
open scoped Classical

theorem bin_anti {i j k l : ℕ} (q : Tray) (hi : i ≤ k) (hj : j ≤ l) : bin q k l ≤ bin q i j := by
  intro Q hQ
  refine mem_bin.mpr ?_
  intro e he
  obtain ⟨hx,hy,ha,hb⟩ := mem_bin.mp hQ _ he
  have hx' := Nat.mul_le_mul_left q.x hi
  have hy' := Nat.mul_le_mul_left q.y hi
  have ha' := Nat.mul_le_mul_left q.a hi
  have hb' := Nat.mul_le_mul_left q.b hi
  unfold allowed
  omega

lemma strip_nn (q : Tray) (i j : ℕ) : 0 ≤ strip q i j :=
  sub_nonneg.mpr (Nat.cast_le.mpr (Submodule.finrank_mono (bin_anti q (Nat.le_succ i) le_rfl)))

lemma bin_empty {q : Tray} {i j : ℕ}
    (h : q.capD < q.x*i+j ∨ q.capW < q.y*i+2*j ∨ q.A ≤ q.a*i ∨ q.B ≤ q.b*i) :
    bin q i j = ⊥ := by
  refine le_bot_iff.mp ?_
  intro f hf
  rw [Submodule.mem_bot]
  by_contra hn
  obtain ⟨e,he⟩ := support_nonempty.mpr hn
  obtain ⟨h₀,h₁,h₂,h₃⟩ := mem_bin.mp hf e he
  omega

def limit (q : Tray) (i : ℕ) := min (q.depth i) (q.room i / 2)

lemma strip_end (q : Tray) (i k : ℕ) (h : limit q i ≤ k) : strip q i (k+1) = 0 := by
  have he : bin q i (k+1) = ⊥ := by
    apply bin_empty
    unfold limit Tray.depth Tray.room at h
    omega
  have he' := le_bot_iff.mp ((bin_anti q (Nat.le_succ i) (le_refl (k+1))).trans_eq he)
  rw [strip,he,he',sub_self]

def pulse (a b n j : ℕ) (x : ℚ) : ℚ :=
  if a+b*j ≤ n ∧ n < a+b*(j+1) then x else 0

lemma pulse_nn {x : ℚ} (hx : 0 ≤ x) (a b n j : ℕ) : 0 ≤ pulse a b n j x := by
  unfold pulse
  split <;> first | assumption | exact le_rfl

lemma pulse_sum {x : ℚ} (hx : 0 ≤ x) (a b N j : ℕ) :
    (∑ n ∈ range N, pulse a b n j x) ≤ b*x := by
  unfold pulse
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) hx
  have h := card_le_card (show (range N).filter (fun n => a+b*j ≤ n ∧ n < a+b*(j+1)) ⊆
      Ico (a+b*j) (a+b*(j+1)) from fun n hn => mem_Ico.mpr (mem_filter.mp hn).2)
  rw [Nat.card_Ico] at h
  rw [Nat.mul_succ] at h ⊢
  omega

def course (a b N n : ℕ) (x : ℕ → ℚ) : ℚ := ∑ j ∈ range N, pulse a b n j (x j)

lemma course_nn {N : ℕ} {x : ℕ → ℚ} (hx : ∀ j < N, 0 ≤ x j) (a b n : ℕ) :
    0 ≤ course a b N n x :=
  sum_nonneg fun j hj => pulse_nn (hx j (mem_range.mp hj)) _ _ _ _

lemma course_sum {N : ℕ} {x : ℕ → ℚ} (hx : ∀ j < N, 0 ≤ x j) (a b H : ℕ) :
    (∑ n ∈ range H, course a b N n x) ≤ b * ∑ j ∈ range N, x j := by
  unfold course
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun j hj => pulse_sum (hx j (mem_range.mp hj)) a b H j

lemma course_le {a b n j N : ℕ} {x : ℕ → ℚ} (hx : ∀ j < N, 0 ≤ x j)
    (hj : j < N) (hl : a+b*j ≤ n) (hu : n < a+b*(j+1)) : x j ≤ course a b N n x := by
  have hh := single_le_sum (f:=fun t => pulse a b n t (x t))
    (fun t ht => pulse_nn (hx t (mem_range.mp ht)) _ _ _ _) (mem_range.mpr hj)
  exact le_trans (by simp [pulse,hl,hu]) hh

def upfront (q : Tray) (i a c n : ℕ) :=
  pulse 0 a n 0 (strip q i 0) + course a c (limit q i) n (fun j => strip q i (j+1))

lemma early {q : Tray} {i a c n : ℕ} (h : n < a) :
    strip q i 0 ≤ upfront q i a c n := by
  unfold upfront
  have h₁ := course_nn (N:=limit q i) (x:=fun j => strip q i (j+1))
    (fun _ _ => strip_nn _ _ _) a c n
  exact le_add_of_le_of_nonneg (by simp [pulse,h]) h₁

lemma late {q : Tray} {i a c n : ℕ} (hc : 0 < c) (h : a ≤ n) :
    strip q i (min (limit q i) ((n-a)/c)+1) ≤ upfront q i a c n := by
  unfold upfront
  refine le_add_of_nonneg_of_le (pulse_nn (strip_nn ..) ..) ?_
  by_cases h₀ : limit q i ≤ (n-a)/c
  · rw [min_eq_left h₀,strip_end q i _ le_rfl]
    exact course_nn (fun _ _ => strip_nn _ _ _) _ _ _
  rw [min_eq_right (le_of_not_ge h₀)]
  refine course_le (fun _ _ => strip_nn _ _ _) (lt_of_not_ge h₀) ?_ ?_
  · have := Nat.mul_div_le (n-a) c
    omega
  have ha := Nat.mod_add_div (n-a) c
  have hb := Nat.mod_lt (n-a) hc
  rw [Nat.mul_succ]
  omega

end Iris71.Geo.Radial.Sextic
end
end

section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω

def start (i τ t cut : ℕ) := t*i + τ*cut

def residual (q : Tray) (i τ t c cut R₀ n : ℕ) (B : ℕ → ℕ → ℚ) :=
  ∑ j ∈ range (limit q i+1), course (start i τ t cut+c*j) τ R₀ n (B j)

structure Pricing (q : Tray) (i τ t c cut p M R₀ : ℕ) (μ : ℚ) (B : ℕ → ℕ → ℚ) : Prop where
  nonneg : ∀ j ≤ limit q i, ∀ m < R₀, 0 ≤ B j m
  rows : ∀ n, start i τ t cut ≤ n → ∃ r : Row q i τ t c (n+1) p M μ,
    r.k = min (limit q i) ((n-start i τ t cut)/c) ∧ r.pay ≤ residual q i τ t c cut R₀ n B

variable {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
variable {L T den num : V₃} {d A B i τ t c n p M d₀ w₀ k cut R₀ I₀ : ℕ}
variable {μ : ℚ} {q : Tray} {U : System} {P : Ideal R}
variable {Δ : Finset K} {Z₅ : K → Fin 5 → Ω} {Y₂ : K → Fin 2 → Ω}

def amount (q : Tray) (i τ t c cut R₀ n : ℕ) (B : ℕ → ℕ → ℚ) :=
  upfront q i (start i τ t cut) c n + residual q i τ t c cut R₀ n B

theorem Data.level (g : Data F H G (planeA F) (planeB F) L T den num)
    (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d)
    (reg : ∀ z ∈ Δ, Regular F (jetH H) (botH H) (Z₅ z))
    (tag : ∀ z ∈ Δ, aeval (Z₅ z) (pderiv 3 F) ≠ 0)
    (hc₀ : 0 < c) (ht : t ≤ c) (hc : c ≤ τ) (he : ∀ z ∈ Δ, Z₅ z 4 = Z₅ z 3^p)
    (hy : ∀ z ∈ Δ, Y₂ z = ![Z₅ z 3,Z₅ z 0]) (hi : Set.InjOn Y₂ (Δ:Set K))
    (hprice : PointPrice Y₂ Δ μ) (hμ : 0 ≤ μ)
    (hU : U ≤ bin (tray F A B d₀ w₀) 0 0)
    (hon : ∀ v ∈ U, ∀ z ∈ Δ, WOrd (jetWeights τ t c) (Z₅ z) v (n+1))
    (hend : bin (tray F A B d₀ w₀) I₀ 0 = ⊥)
    (b : ℕ → ℕ → ℕ → ℚ)
    (hpay : ∀ i < I₀, Pricing (tray F A B d₀ w₀) i τ t c cut p Δ.card R₀ μ (b i)) :
    (finrank Ω U:ℚ) ≤ ∑ i ∈ range I₀, amount (tray F A B d₀ w₀) i τ t c cut R₀ n (b i) := by
  have hs := le_bot_iff.mp ((success_le l hU I₀).trans_eq hend)
  let rank := fun i => (finrank Ω (successive U F i):ℚ)
  have ht₀ : (finrank Ω U:ℚ) = ∑ i ∈ range I₀, (rank i - rank (i+1)) := by
    rw [sum_range_sub']
    unfold rank
    rw [success_zero,hs,finrank_bot,Nat.cast_zero,sub_zero]
  rw [ht₀]
  apply sum_le_sum
  intro i hi'
  have pr := hpay i (mem_range.mp hi')
  unfold amount
  by_cases h : n < start i τ t cut
  · refine (empty_step law l hU i).trans (le_add_of_le_of_nonneg (early h) ?_)
    exact sum_nonneg fun j hj =>
      course_nn (pr.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _
  obtain ⟨r,hk',hr⟩ := pr.rows n (le_of_not_gt h)
  refine (g.step law l reg tag ht hc he hy hi hprice hμ hU hon r).trans (add_le_add ?_ hr)
  rw [hk']
  exact late hc₀ (le_of_not_gt h)

end Iris71.Geo.Radial.Sextic
end
end

section
set_option maxHeartbeats 2700000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω

def rankBox (q : Tray) (i j : ℕ) := (finrank Ω (bin q i j):ℚ)

def volume (q : Tray) (i R₀ : ℕ) (b : ℕ → ℕ → ℚ) :=
  ∑ j ∈ range (limit q i+1), ∑ m ∈ range R₀, b j m

lemma amount_sum {q : Tray} {i τ t c cut p M R₀ : ℕ} {μ : ℚ} {b : ℕ → ℕ → ℚ}
    (pr : Pricing q i τ t c cut p M R₀ μ b) (H₀ : ℕ) :
    (∑ n ∈ range H₀, amount q i τ t c cut R₀ n b) ≤
      (start i τ t cut:ℚ) * strip q i 0 +
      c * (∑ j ∈ range (limit q 0), strip q i (j+1)) + τ * volume q i R₀ b := by
  have hlim : limit q i ≤ limit q 0 := by unfold limit Tray.depth Tray.room; omega
  unfold amount upfront residual volume
  rw [sum_add_distrib,sum_add_distrib]
  refine add_le_add (add_le_add (pulse_sum (strip_nn ..) ..) ?_) ?_
  · refine (course_sum (x:=fun j => strip q i (j+1)) (N:=limit q i)
      (fun _ _ => strip_nn ..) _ _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (range_mono hlim) (fun _ _ _ => strip_nn ..)) (Nat.cast_nonneg _)
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun j hj =>
    course_sum (pr.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _

lemma tail_sum (q : Tray) (I₀ j : ℕ) :
    ∑ i ∈ range I₀, strip q i j ≤ rankBox q 0 j := by
  change (∑ i ∈ range I₀, (rankBox q i j - rankBox q (i+1) j)) ≤ _
  rw [sum_range_sub']
  exact sub_le_self _ (Nat.cast_nonneg _)

lemma weighted_tail (q : Tray) (I₀ : ℕ) :
    ∑ i ∈ range I₀, (i:ℚ) * strip q i 0 ≤ ∑ i ∈ range I₀, rankBox q (i+1) 0 := by
  let f := fun i => rankBox q i 0
  have h : ∑ i ∈ range I₀, (i:ℚ) * strip q i 0 =
      ∑ i ∈ range I₀, ((i:ℚ)*f i-((i+1:ℕ):ℚ)*f (i+1)+f (i+1)) := by
    apply sum_congr rfl
    intro i _
    change (i:ℚ)*(f i-f (i+1)) = _
    push_cast
    ring
  rw [h,sum_add_distrib,sum_range_sub' (fun i => (i:ℚ)*f i),Nat.cast_zero,zero_mul]
  exact add_le_of_nonpos_left (sub_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

def bill (q : Tray) (τ t c cut I₀ R₀ : ℕ) (b : ℕ → ℕ → ℕ → ℚ) :=
  t * (∑ i ∈ range I₀, rankBox q (i+1) 0) + (τ:ℚ)*cut*rankBox q 0 0 +
  c * (∑ j ∈ range (limit q 0),rankBox q 0 (j+1)) + τ * ∑ i ∈ range I₀, volume q i R₀ (b i)

lemma charges_sum {q : Tray} {τ t c cut p M I₀ R₀ : ℕ} {μ : ℚ} {b : ℕ → ℕ → ℕ → ℚ}
    (pr : ∀ i < I₀, Pricing q i τ t c cut p M R₀ μ (b i)) (H₀ : ℕ) :
    (∑ n ∈ range H₀, ∑ i ∈ range I₀, amount q i τ t c cut R₀ n (b i)) ≤
      bill q τ t c cut I₀ R₀ b := by
  rw [sum_comm]
  refine (sum_le_sum (fun i hi => amount_sum (pr i (mem_range.mp hi)) H₀)).trans ?_
  unfold bill start
  simp only [Nat.cast_add,Nat.cast_mul,add_mul,sum_add_distrib,mul_assoc,←mul_sum]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) le_rfl
  · exact mul_le_mul_of_nonneg_left (weighted_tail ..) (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (tail_sum ..) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  rw [sum_comm]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => tail_sum ..) (Nat.cast_nonneg _)

theorem total {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
    {d A B τ t c p d₀ w₀ cut R₀ I₀ : ℕ} {μ : ℚ} {P : Ideal R}
    {Δ : Finset K} {Z₅ : K → Fin 5 → Ω} {Y₂ : K → Fin 2 → Ω}
    (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d) (graph : InGraph P F H)
    (hx : planeX F = 6) (hy : planeY F = 1)
    (reg : ∀ z ∈ Δ, Regular F (jetH H) (botH H) (Z₅ z))
    (tag : ∀ z ∈ Δ, aeval (Z₅ z) (pderiv 3 F) ≠ 0)
    (hc₀ : 0 < c) (ht : t ≤ c) (hc : c ≤ τ) (he : ∀ z ∈ Δ, Z₅ z 4 = Z₅ z 3^p)
    (hY : ∀ z ∈ Δ, Y₂ z = ![Z₅ z 3,Z₅ z 0]) (hi : Set.InjOn Y₂ (Δ:Set K))
    (hprice : PointPrice Y₂ Δ μ) (hμ : 0 ≤ μ)
    (U : ℕ → System) (hU : ∀ n, U n ≤ bin (tray F A B d₀ w₀) 0 0)
    (hon : ∀ n, ∀ v ∈ U n, ∀ z ∈ Δ, WOrd (jetWeights τ t c) (Z₅ z) v (n+1))
    (hend : bin (tray F A B d₀ w₀) I₀ 0 = ⊥)
    (b : ℕ → ℕ → ℕ → ℚ)
    (hpay : ∀ i < I₀, Pricing (tray F A B d₀ w₀) i τ t c cut p Δ.card R₀ μ (b i)) (H₀ : ℕ) :
    (∑ n ∈ range H₀, (finrank Ω (U n):ℚ)) ≤ bill (tray F A B d₀ w₀) τ t c cut I₀ R₀ b := by
  have h := graph.lift.fits law.free
  rw [hx,hy] at h
  obtain ⟨L,T,den,num,g⟩ := rational_graph law graph.proportional h
  refine le_trans (sum_le_sum ?_) (charges_sum hpay H₀)
  intro n _
  exact g.level law l reg tag hc₀ ht hc he hY hi hprice hμ (hU n) (hon n) hend b hpay
end Iris71.Geo.Radial.Sextic
end
end

section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {P : Ideal R} {d : ℕ} {F Q J D N : R} {G : Root F}
variable {g : Decoders} {s : K} {t Γ : Finset K} {h : ℕ}
variable {H : Raw}

/-- Add the first label derivative to the exceptional equation, so that
removing the plane costs only two pole powers at every other point. -/
theorem sextic_nonsmooth_bound (q : PlaneLaw P F d) (p : InGraph P F H) (h : TwoLight P)
    (l : Law F (jetH H) (topH H) (botH H) G)
    (hx : planeX F = 6) (hy : planeY F = 1)
    (ha : 0 < planeA F) (ha' : planeA F ≤ 11000) :
    ∃ f : MvPolynomial (Fin 2) Ω, f ≠ 0 ∧
      degreeOf 0 f ≤ 8*(planeA F+p7000*planeB F) ∧ degreeOf 1 f ≤ 43 ∧
      ∀ z : Fin 5 → Ω, z 4 = z 3 ^ p7000 → aeval z F = 0 → aeval z (jetH H) = 0 →
        ¬Smooth F (jetH H) (botH H) z → f ∈ thick ![z 3,z 0] 1 := by
  have hn : pderiv 3 F ≠ 0 := by
    apply pderiv_ne_zero_of_natCast_ne_zero
    change (planeA F:Ω) ≠ 0
    rw [Ne,CharP.cast_eq_zero_iff Ω p7000]
    exact fun hz => (show planeA F < p7000 by unfold p7000;omega).not_ge (Nat.le_of_dvd ha hz)
  have hp : ¬ F ∣ exceptionEq F (topH H) (botH H) * pderiv 3 F := by
    intro hh
    have := (l.prime.dvd_or_dvd hh).resolve_left (exception_proper q p h l)
    exact (partial_smaller hn).not_ge (totalDegree_le_of_dvd_of_isDomain this hn)
  have he := freeW_mul l.exception_free (deriv_free l.free 3)
  have hd := l.exception_dims.mul ((dims_plane l.free).partial 3)
  rw [hx,hy] at hd
  obtain ⟨f,hf,hb,ho⟩ := meet_polynomial l.prime l.free l.balance.positive l.balance.ordered
    he hp hd (by decide)
  have h₁ : degreeOf 1 f ≤ 8 * planeA F := (hb 1).trans_eq (by
    simp [widths,hy]; ring)
  have h₂ : degreeOf 2 f ≤ 8 * planeB F := (hb 2).trans_eq (by
    simp [widths,hy]; ring)
  obtain ⟨h₀,hh,hy'⟩ := collapse_bounds hf (h₁.trans_lt (show 8 * planeA F < p7000 by unfold p7000;omega))
  refine ⟨_,h₀,hh.trans ?_,hy'.trans ((hb 0).trans_eq ?_),?_⟩
  · exact (Nat.add_le_add h₁ (Nat.mul_le_mul_left _ h₂)).trans_eq (by ring)
  · simp [widths,hx,hy]
  intro z hz hx' hj he'
  apply collapse_order hz (ho z hx' ?_)
  rw [map_mul]
  by_cases hreg : Regular F (jetH H) (botH H) z
  · exact mul_eq_zero_of_right _ (by by_contra hs;exact he' ⟨hreg,hs⟩)
  exact mul_eq_zero_of_left (exception_zero p l hx' hj hreg) _

theorem sextic_nonsmooth_price {μ : ℚ} (price : PointPrice (pair g s) t μ)
    (hμ : 0 ≤ μ) (hr : μ*43 ≤ 1/100)
    (hs : Γ ⊆ t) (q : PlaneLaw P F d) (p : InGraph P F H)
    (l : Law F (jetH H) (topH H) (botH H) G) (light : TwoLight P)
    (on₀ : On g s P Γ) (nz : ∀ z ∈ Γ, ¬Smooth F (jetH H) (botH H) (point g s z))
    (hx : planeX F = 6) (hy : planeY F = 1)
    (ha : 0 < planeA F) (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) :
    (Γ.card:ℚ) ≤ 5000*p7000*planeB F := by
  obtain ⟨f,hf,he,hd,hz⟩ := sextic_nonsmooth_bound q p light l hx hy ha ha'
  have hc := repeat_bound (d:=43) (m:=1) (e:=8*(planeA F+p7000*planeB F))
    (u:=1/100) (pair_injective g s).injOn (restrict_price price hs) hμ (by decide) (by norm_num)
    (by simpa using hr) hf he hd
    (fun z he => hz _ (seeds_eq g s z) (on₀ z he F q.mem) (on₀ z he (jetH H) p.graph.law) (nz z he))
  have hu : cost (1/100) ≤ 9 := by norm_num [cost]
  have hk := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (show (0:ℚ) ≤ 43 by norm_num))
    (show (0:ℚ) ≤ 8*((planeA F:ℚ)+p7000*planeB F) by positivity)
  have ha₁ : (planeA F:ℚ) ≤ 11000 := by exact_mod_cast ha'
  have hb₁ : 1 ≤ (planeB F:ℚ) := by exact_mod_cast hb
  push_cast at hc
  norm_num [p7000] at hk hc ⊢
  linarith only [hk,hc,ha₁,hb₁]

end Iris71.Geo.Radial
end
end

section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ : Finset K}
variable {d A B τ t c d₀ w₀ cut R₀ I₀ M : ℕ} {μ : ℚ}

/-- A rank surplus excludes any system with at least M regular labels. The
exceptional labels pay a separate term linear in the second tag degree. -/
theorem bound (l : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hx : planeX F = 6) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (on₀ : On g s P Γ)
    (hprice : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*43 ≤ 1/100)
    (hc₀ : 0 < c) (ht : t ≤ c) (hc : c ≤ τ)
    (U : ℕ → System) (hU : ∀ n, U n ≤ bin (tray F A B d₀ w₀) 0 0)
    (hon : ∀ n, ∀ v ∈ U n, ∀ z ∈ Γ, WOrd (jetWeights τ t c) (point g s z) v (n+1))
    (hend : bin (tray F A B d₀ w₀) I₀ 0 = ⊥) (b : ℕ → ℕ → ℕ → ℚ)
    (hpay : ∀ i < I₀, Pricing (tray F A B d₀ w₀) i τ t c cut p7000 M R₀ μ (b i)) (H₀ : ℕ)
    (hsurplus : bill (tray F A B d₀ w₀) τ t c cut I₀ R₀ b < ∑ n ∈ range H₀, (finrank Ω (U n):ℚ)) :
    Γ.card < M + 5000*p7000*planeB F := by
  obtain ⟨G,law⟩ := make_law l graph (by omega)
  letI : Fact (Irreducible (plane F)) := ⟨law.irred⟩
  let ok (z : K) := Smooth F (jetH H) (botH H) (point g s z)
  let good := Γ.filter ok
  let bad := Γ.filter fun z => ¬ok z
  have hbad' := sextic_nonsmooth_price hprice hμ hr (show bad ⊆ Γ from filter_subset _ _) l graph
    law light (fun z hz => on₀ z (mem_filter.mp hz).1) (fun z hz => (mem_filter.mp hz).2) hx hy ha ha' hb
  have hbad : bad.card ≤ 5000*p7000*planeB F := by exact_mod_cast hbad'
  have hcount : good.card + bad.card = Γ.card := card_filter_add_card_filter_not ok
  by_contra! hh
  obtain ⟨Δ,hsub,hcard⟩ := exists_subset_card_eq (show M ≤ good.card by omega)
  have hΓ : Δ ⊆ Γ := hsub.trans (filter_subset _ _)
  have hok (z : K) (hz : z ∈ Δ) : Smooth F (jetH H) (botH H) (point g s z) :=
    (mem_filter.mp (hsub hz)).2
  apply hsurplus.not_ge
  exact total (Z₅:=point g s) (Y₂:=pair g s) (p:=p7000) law l graph hx hy
    (fun z hz => (hok z hz).1) (fun z hz => (hok z hz).2) hc₀ ht hc (fun z _ => seeds_eq g s z)
    (fun z _ => rfl) (pair_injective g s).injOn (restrict_price hprice hΓ) hμ U hU
    (fun n v hv z hz => hon n v hv z (hΓ hz)) hend b (by rw [hcard];exact hpay) H₀
end Iris71.Geo.Radial.Sextic
end
end
