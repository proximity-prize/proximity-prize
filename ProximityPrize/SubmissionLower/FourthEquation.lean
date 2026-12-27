import ProximityPrize.SubmissionLower.Arc035
import ProximityPrize.SubmissionLower.FourthLeftSum
import ProximityPrize.SubmissionLower.FourthRightSum
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed.Fourth
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
abbrev Pair (α : k) := Image α 136 × Image α 135

def rhs (α : k) : Form k →ₗ[k] Pair α :=
  ((project α 136).comp (LinearMap.mulLeft k (xx 3))).prod (project α 135)

theorem rhs_val (α : k) (G : Form k) :
    rhs α G = (project α 136 (xx 3 * G), project α 135 G) := rfl

def descend (α : k) : Image α 136 →ₗ[k] Pair α :=
  ((closed α 136).restrictScalars k).liftQ (rhs α) (by
    intro G hG
    have h : lineX α^136 ∣ G := Ideal.mem_span_singleton.mp hG
    rw [LinearMap.mem_ker, rhs_val, Prod.mk_eq_zero, project_zero, project_zero]
    exact ⟨dvd_mul_of_dvd_right h _, (pow_dvd_pow _ (by decide : 135 ≤ 136)).trans h⟩)

theorem descend_val (α : k) (G : Form k) : descend α (project α 136 G) = rhs α G := rfl

def up (α : k) : Image α 131 →ₗ[k] Image α 135 :=
  ((closed α 131).restrictScalars k).liftQ
    ((project α 135).comp (LinearMap.mulLeft k (lineX α ^ 4))) (by
      intro G hG
      have h : lineX α^131 ∣ G := Ideal.mem_span_singleton.mp hG
      rw [LinearMap.mem_ker, LinearMap.comp_apply,LinearMap.mulLeft_apply,project_zero]
      rw [show 135=4+131 by decide,pow_add]
      exact mul_dvd_mul dvd_rfl h)

theorem up_val (α : k) (G : Form k) :
    up α (project α 131 G) = project α 135 (lineX α ^ 4 * G) := rfl

def earlyKeys := FourthRight.tiles.sigma fun x => range (min 4 (FourthRight.charge 136 x))

theorem early_count : earlyKeys.card + FourthRight.bill 132 = FourthRight.bill 136 := by
  simp only [earlyKeys,card_sigma,card_range,FourthRight.bill,←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold FourthRight.charge Tickets.Joint.fee
  dsimp only
  omega

def early (α : k) : Submodule k (Pair α) :=
  Submodule.span k (Set.range fun j : ↥earlyKeys => descend α (col α 136 j.val.1 j.val.2))

instance finite_early : Module.Finite k (early α) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem early_bound (α : k) : finrank k (early α) ≤ earlyKeys.card := by
  rw [early,←Fintype.card_coe]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _

def together (α : k) : Submodule k (Pair α) :=
  ((FourthLeft.targets α 136).map (LinearMap.inl k _ _) ⊔
    (FourthRight.targets α 131).map ((LinearMap.inr k _ _).comp (up α))) ⊔ early α

instance finite_together : Module.Finite k (together α) := by
  unfold together
  infer_instance

private theorem sup_le_add {M : Type} [AddCommGroup M] [Module k M] (S T : Submodule k M)
    [Module.Finite k S] [Module.Finite k T] :
    finrank k (S ⊔ T : Submodule k M) ≤ finrank k S + finrank k T :=
  (Nat.le_add_right ..).trans (Submodule.finrank_sup_add_finrank_inf_eq S T).le

theorem together_bound (α : k) :
    finrank k (together α) ≤ FourthLeft.bill 136 + FourthRight.bill 131 + earlyKeys.card := by
  unfold together
  refine (sup_le_add _ _).trans (Nat.add_le_add ?_ (early_bound _))
  refine (sup_le_add _ _).trans (Nat.add_le_add ?_ ?_)
  · exact (Submodule.finrank_map_le _ _).trans (FourthLeft.targets_bound ..)
  · exact (Submodule.finrank_map_le _ _).trans (FourthRight.targets_bound ..)

theorem from_left {v : Image α 136} (h : v ∈ FourthLeft.targets α 136) :
    (v, (0 : Image α 135)) ∈ together α :=
  Submodule.mem_sup_left (Submodule.mem_sup_left ⟨v,h,rfl⟩)

theorem from_right {v : Image α 131} (h : v ∈ FourthRight.targets α 131) :
    ((0 : Image α 136),up α v) ∈ together α :=
  Submodule.mem_sup_left (Submodule.mem_sup_right ⟨v,h,rfl⟩)

theorem spill (α : k) (h : ℕ) (ha : a+b+c+d ≤ 182) (hw : b+2*c+3*d ≤ 76)
    (hd : d ≤ 21) (hc : c+d ≤ 33) (htop : FourthRight.headroom (a+b+c+d) (b+c+d)) :
    project α 136 (xx 3 * (unitJet α).raw (h+4) a b c d) ∈ FourthLeft.targets α 136 := by
  have hh : a+b+c+d + (b+c+d) ≤ 228 := by
    unfold FourthRight.headroom FourthRight.topCap at htop
    omega
  have M := FourthLeft.raw_tile α h 136 (a:=a+1) (b:=b) (c:=c) (d:=d)
    (by omega) (by omega) (by omega) (by omega) (by unfold FourthLeft.headroom FourthLeft.topCap; omega)
  have N := FourthLeft.raw_tile α (h+1) 136 (a:=a) (b:=b+1) (c:=c) (d:=d)
    (by omega) (by omega) (by omega) (by omega) (by unfold FourthLeft.headroom FourthLeft.topCap; omega)
  have P := FourthLeft.raw_tile α (h+2) 136 (a:=a) (b:=b) (c:=c+1) (d:=d)
    (by omega) (by omega) (by omega) (by omega) (by unfold FourthLeft.headroom FourthLeft.topCap; omega)
  have S := FourthLeft.raw_tile α (h+3) 136 (a:=a) (b:=b) (c:=c) (d:=d+1)
    (by omega) (by omega) (by omega) (by omega) (by unfold FourthLeft.headroom FourthLeft.topCap; omega)
  have L := Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ M N) P) S
  rw [← map_sub,← map_add,← map_sub] at L
  convert L using 2
  simp only [Jet.raw,unitJet,pow_add,pow_one]
  unfold lead
  ring

theorem late (α : k) (h : ℕ) (ha : a+b+c+d ≤ 182) (hw : b+2*c+3*d ≤ 76)
    (hd : d ≤ 21) (hc : c+d ≤ 33) (htop : FourthRight.headroom (a+b+c+d) (b+c+d)) :
    rhs α ((unitJet α).raw (h+4) a b c d) ∈ together α := by
  have H := from_left (spill α h ha hw hd hc htop)
  have G := from_right (FourthRight.raw_tile α h 131 ha hw hd hc htop)
  rw [up_val] at G
  have HH := Submodule.add_mem _ H G
  rw [Prod.mk_add_mk,add_zero,zero_add] at HH
  rw [rhs_val]
  convert HH using 3
  simp only [unitJet,Jet.raw,pow_add]
  ring

theorem descend_targets (α : k) :
    FourthRight.targets α 136 ≤ (together α).comap (descend α) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨⟨x,h⟩,hx⟩,rfl⟩
  rw [FourthRight.keys, mem_sigma,mem_range] at hx
  change descend α (col α 136 x h) ∈ together α
  by_cases hh : h < 4
  · have H : (⟨x,h⟩ : Σ _ : Shape, ℕ) ∈ earlyKeys :=
      mem_sigma.mpr ⟨hx.1,mem_range.mpr (lt_min hh hx.2)⟩
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range.mpr ⟨⟨_,H⟩,rfl⟩))
  obtain ⟨hl,hw,hd,hc,ht⟩ := FourthRight.tile.mp hx.1
  rw [deg_eq] at hl ht
  rw [ord_eq] at hw
  rw [col,descend_val,←Nat.sub_add_cancel (Nat.le_of_not_gt hh)]
  exact late α (h-4) hl hw hd hc ht

def signal (α β : k) : Form k × Form k →ₗ[k] Pair α :=
  ((LinearMap.inl k _ _).comp (channel α β 136)).coprod
    ((descend α).comp (channel α β 136))

theorem signal_val (α β : k) (F G : Form k) :
    signal α β (F,G) =
      (project α 136 (tube α β F + xx 3 * tube α β G), project α 135 (tube α β G)) := by
  rw [map_add]
  change (((project α 136 (tube α β F),0) : Pair α) + rhs α (tube α β G)) = _
  rw [rhs_val,Prod.mk_add_mk,zero_add]

abbrev Left (k : Type) [Field k] := FourthLeft.collect k 132050 (136*178363-0)
abbrev Right (k : Type) [Field k] := FourthRight.collect k 132050 (136*178363-132050)
abbrev Both (k : Type) [Field k] := ↥(Left k) × ↥(Right k)

def send (α β : k) : Both k →ₗ[k] Pair α :=
  (signal α β).comp ((Left k).subtype.prodMap (Right k).subtype)

theorem sent (α β : k) :
    (⊤ : Submodule k (Both k)).map (send α β) ≤ together α := by
  rintro _ ⟨⟨F,G⟩,_,rfl⟩
  have L := FourthLeft.collected α β 136 132050 (136*178363-0) ⟨F.1,F.2,rfl⟩
  have H := FourthRight.collected α β 136 132050 (136*178363-132050) ⟨G.1,G.2,rfl⟩
  exact Submodule.add_mem _ (from_left L) (descend_targets α H)

theorem sent_bound (α β : k) :
    finrank k ↥((⊤ : Submodule k (Both k)).map (send α β)) ≤
      FourthLeft.bill 136 + FourthRight.bill 131 + earlyKeys.card :=
  (Submodule.finrank_mono (sent α β)).trans (together_bound _)


theorem combined_surplus :
    FourthLeft.heightSum 132050 (136*178363-0) +
      FourthRight.heightSum 132050 (136*178363-132050) =
      262144*(FourthLeft.bill 136 + FourthRight.bill 131 + earlyKeys.card) + 2644488800 := by
  have he := early_count
  rw [FourthRight.calc2, FourthRight.calc1] at he
  rw [FourthLeft.calc0, FourthRight.calc0, FourthLeft.calc1, FourthRight.calc3]
  omega

private theorem pair_dimension {U V : Type} [AddCommGroup U] [AddCommGroup V]
    [Module k U] [Module k V] [Module.Finite k U] [Module.Finite k V] :
    finrank k (U × V) = finrank k U + finrank k V := Module.finrank_prod

theorem interpolate {ι : Type} [Fintype ι] (pin msg : ι → k)
    (hn : Fintype.card ι = 262144) :
    ∃ F ∈ Left k, ∃ G ∈ Right k, (F ≠ 0 ∨ G ≠ 0) ∧
      ∀ i, lineX (pin i)^136 ∣ tube (pin i) (msg i) F + xx 3 * tube (pin i) (msg i) G ∧
        lineX (pin i)^135 ∣ tube (pin i) (msg i) G := by
  by_contra he
  have hk (x : Both k) (_ : x ∈ (⊤ : Submodule k (Both k)))
      (hx : ∀ i, send (pin i) (msg i) x = 0) : x ∈ (⊥ : Submodule k (Both k)) := by
    refine (Submodule.mem_bot k).mpr ?_
    by_contra h₀
    apply he
    refine ⟨x.1.1,x.1.2,x.2.1,x.2.2,?_,?_⟩
    · by_contra! h
      exact h₀ (Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))
    intro i
    have H := hx i
    change signal (pin i) (msg i) (x.1.val,x.2.val) = 0 at H
    rwa [signal_val,Prod.mk_eq_zero,project_zero,project_zero] at H
  let : ∀ i : ι, Module k (Pair (pin i)) := fun i => inferInstanceAs (Module k (Pair (pin i)))
  have H := simultaneous (k:=k) (M:=Both k) (V:=⊤) (W:=⊥) (I:=ι) (P:=fun i => Pair (pin i)) (fun i => send (pin i) (msg i)) hk
  have h₀ : finrank k (Both k) =
      FourthLeft.heightSum 132050 (136*178363-0) +
      FourthRight.heightSum 132050 (136*178363-132050) := by
    exact (pair_dimension (k:=k) (U:=↥(Left k)) (V:=↥(Right k))).trans
      (congrArg₂ Nat.add (series_dim k FourthLeft.tiles (fun x => 136*178363-0-132050*x.degree))
        (series_dim k FourthRight.tiles (fun x => 136*178363-132050-132050*x.degree)))
  rw [finrank_bot,Nat.add_zero,finrank_top,h₀,combined_surplus] at H
  have ht := H.trans (sum_le_sum (fun i _ => sent_bound (pin i) (msg i)))
  rw [sum_const,card_univ,hn,smul_eq_mul] at ht
  omega

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}
variable {P : Polynomial k}

def last (P : Polynomial k) := Polynomial.derivative (state P 3)

theorem higher (α : k) (P : Polynomial k) :
    localX α^5 ∣ 4*defect (localX α) (Polynomial.C (P.eval α)) (state P) + localX α^4*last P := by
  induction P using Polynomial.induction_on with
  | C x => simp [last,defect,state]
  | add P Q hp hq =>
    convert dvd_add hp hq using 1
    simp only [last, Polynomial.eval_add,state_add,defect,map_add,Pi.add_apply]
    ring
  | monomial n x hp =>
    generalize he : Polynomial.C x*Polynomial.X^n = P at hp
    rw [pow_succ _ n,←mul_assoc,he,Polynomial.eval_mul,Polynomial.eval_X]
    have h : 4*defect (localX α) (Polynomial.C (P.eval α*α)) (state (P*Polynomial.X)) +
        localX α^4*last (P*Polynomial.X) = Polynomial.C α *
        (4*defect (localX α) (Polynomial.C (P.eval α)) (state P) + localX α^4 * last P) +
        localX α^5 * last P := by
      rw [last,last,state_mul]
      simp only [defect,tick,Matrix.cons_val,Pi.add_apply,localX,map_mul,
        Polynomial.derivative_add,Polynomial.derivative_mul,Polynomial.derivative_X,state,
        Polynomial.derivative_ofNat]
      ring
    rw [h]
    exact dvd_add (dvd_mul_of_dvd_right hp _) (dvd_mul_right ..)

variable [CharP k 2130706433]

theorem read_four (hp : P.eval α = β)
    (hF : lineX α^136 ∣ tube α β F + xx 3 * tube α β G)
    (hG : lineX α^135 ∣ tube α β G) :
    localX α^136 ∣ 24 * eval (state P) F - last P * eval (state P) G := by
  subst β
  obtain ⟨y,h₁,h₂,h₃,h₄⟩ :=
    (state_moves α P).output (six_unit (RingHom.id (Polynomial k)))
  have ht (U : Form k) : eval y (tube α (P.eval α) U) = eval (state P) U := by
    induction U using MvPolynomial.induction_on with
    | C p => rw [tube_C,eval_C,eval_C]
    | add U V h k => rw [map_add,map_add,map_add,h,k]
    | mul_X U i ih =>
      rw [map_mul,map_mul,map_mul,ih,tube_X,eval_X]
      congr 1
      fin_cases i <;> simp [lead,lineX,eval_C,eval_X,h₁,h₂,h₃,h₄]
  have h := higher α P
  rw [defect,h₁,h₂,h₃,h₄,show localX α^5=localX α^4*localX α by ring] at h
  have he : localX α ∣ 24*y 3 + last P := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero 4 (show localX α ≠ 0 from Polynomial.X_sub_C_ne_zero α))).mp
    convert h using 1
    ring
  have hy := map_dvd (eval y) hF
  rw [map_pow,lineX,eval_C,map_add,map_mul,ht,ht,eval_X] at hy
  have hh := mul_dvd_mul he (read_order (P:=P) rfl hG)
  rw [←pow_succ'] at hh
  convert dvd_sub (dvd_mul_of_dvd_right hy 24) hh using 1
  ring

theorem vanishing (ρ : K →+* k) (fam : Family) (fit : Fits fam 132050)
    (hF : altitude 132050 F < 136*178363)
    (hG : altitude 132050 G < 136*178363-132050)
    (h : ∀ i, lineX (grid ρ i)^136 ∣ tube (grid ρ i) (word ρ fam i) F +
        xx 3 * tube (grid ρ i) (word ρ fam i) G ∧
        lineX (grid ρ i)^135 ∣ tube (grid ρ i) (word ρ fam i) G)
    {z : K} (hz : z ∈ fam.labels) :
    let P := (fam.g z).map ρ
    24 * eval (state P) F = last P * eval (state P) G := by
  intro P
  have hd : P.natDegree ≤ 132050 := (Polynomial.natDegree_map_le ..).trans (fit z hz)
  have he : (last P).natDegree ≤ 132050 :=
    (Polynomial.natDegree_derivative_le ..).trans ((Nat.sub_le ..).trans (state_deg hd 3))
  by_contra ht
  obtain ⟨s,hs,hq⟩ := chosen ρ fam hz
  have hb := roots_bound (J:=s) (μ:=fun _ => 136) (grid_inj ρ) (sub_ne_zero.mpr ht)
    (fun i hi => read_four (hq i hi) (h i).1 (h i).2)
  rw [sum_const,hs,smul_eq_mul] at hb
  have ha := Polynomial.natDegree_sub_le (24 * eval (state P) F) (last P * eval (state P) G)
  have h1 := Polynomial.natDegree_mul_le (p:=(24:Polynomial k)) (q:=eval (state P) F)
  have h2 := Polynomial.natDegree_mul_le (p:=last P) (q:=eval (state P) G)
  have h3 := read_degree hd F
  have h4 := read_degree hd G
  have h₀ : (24:Polynomial k).natDegree = 0 := by
    rw [←map_ofNat (Polynomial.C (R:=k)),Polynomial.natDegree_C]
  omega

structure Result (ρ : K →+* k) (fam : Family) (F G : Form k) : Prop where
  live : F ≠ 0 ∨ G ≠ 0
  left : F.totalDegree ≤ 183 ∧ Raw.index F ≤ 80
  right : G.totalDegree ≤ 182 ∧ Raw.index G ≤ 76
  fh : altitude 132050 F < 136*178363
  gh : altitude 132050 G < 136*178363-132050
  hits : ∀ z ∈ fam.labels, let P := (fam.g z).map ρ
    24 * eval (state P) F = last P * eval (state P) G

theorem exists_equation (ρ : K →+* k) (fam : Family) (fit : Fits fam 132050) :
    ∃ F G, Result ρ fam F G := by
  obtain ⟨F,hF,G,hG,ne,hit⟩ := interpolate (grid ρ) (word ρ fam) IRSProfile.card_index
  obtain ⟨hf,ha⟩ := (physical_iff (by decide : 0 < 136*178363-0)).mp (FourthLeft.collect_physical hF)
  obtain ⟨hg,hb⟩ := (physical_iff (by decide : 0 < 136*178363-132050)).mp (FourthRight.collect_physical hG)
  exact ⟨F,G,ne,full_box.mp (box_mono le_rfl le_rfl (by decide : 22 ≤ 80) hf),
    full_box.mp (box_mono le_rfl le_rfl (by decide : 21 ≤ 76) hg),
    ha,hb,fun _ hz => vanishing ρ fam fit ha hb hit hz⟩
end Aster71.Contact.JointSeed.Fourth
end
