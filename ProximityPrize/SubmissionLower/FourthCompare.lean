import ProximityPrize.SubmissionLower.FourthLeftSum
import ProximityPrize.SubmissionLower.FourthRightSum
import ProximityPrize.SubmissionLower.Arc035
import ProximityPrize.SubmissionLower.Slateord7_19
set_option linter.all false
set_option Elab.async false

section AgMerge_FourthEquation
set_option autoImplicit false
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

abbrev Left (k : Type) [Field k] := FourthLeft.collect k 132040 (136*178353-0)
abbrev Right (k : Type) [Field k] := FourthRight.collect k 132040 (136*178353-132040)
abbrev Both (k : Type) [Field k] := ↥(Left k) × ↥(Right k)

def send (α β : k) : Both k →ₗ[k] Pair α :=
  (signal α β).comp ((Left k).subtype.prodMap (Right k).subtype)

theorem sent (α β : k) :
    (⊤ : Submodule k (Both k)).map (send α β) ≤ together α := by
  rintro _ ⟨⟨F,G⟩,_,rfl⟩
  have L := FourthLeft.collected α β 136 132040 (136*178353-0) ⟨F.1,F.2,rfl⟩
  have H := FourthRight.collected α β 136 132040 (136*178353-132040) ⟨G.1,G.2,rfl⟩
  exact Submodule.add_mem _ (from_left L) (descend_targets α H)

theorem sent_bound (α β : k) :
    finrank k ↥((⊤ : Submodule k (Both k)).map (send α β)) ≤
      FourthLeft.bill 136 + FourthRight.bill 131 + earlyKeys.card :=
  (Submodule.finrank_mono (sent α β)).trans (together_bound _)


theorem combined_surplus :
    FourthLeft.heightSum 132040 (136*178353-0) +
      FourthRight.heightSum 132040 (136*178353-132040) =
      262144*(FourthLeft.bill 136 + FourthRight.bill 131 + earlyKeys.card) + 1443921080 := by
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
      FourthLeft.heightSum 132040 (136*178353-0) +
      FourthRight.heightSum 132040 (136*178353-132040) := by
    exact (pair_dimension (k:=k) (U:=↥(Left k)) (V:=↥(Right k))).trans
      (congrArg₂ Nat.add (series_dim k FourthLeft.tiles (fun x => 136*178353-0-132040*x.degree))
        (series_dim k FourthRight.tiles (fun x => 136*178353-132040-132040*x.degree)))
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

theorem vanishing (ρ : K →+* k) (fam : Family) (fit : Fits fam 132040)
    (hF : altitude 132040 F < 136*178353)
    (hG : altitude 132040 G < 136*178353-132040)
    (h : ∀ i, lineX (grid ρ i)^136 ∣ tube (grid ρ i) (word ρ fam i) F +
        xx 3 * tube (grid ρ i) (word ρ fam i) G ∧
        lineX (grid ρ i)^135 ∣ tube (grid ρ i) (word ρ fam i) G)
    {z : K} (hz : z ∈ fam.labels) :
    let P := (fam.g z).map ρ
    24 * eval (state P) F = last P * eval (state P) G := by
  intro P
  have hd : P.natDegree ≤ 132040 := (Polynomial.natDegree_map_le ..).trans (fit z hz)
  have he : (last P).natDegree ≤ 132040 :=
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
  fh : altitude 132040 F < 136*178353
  gh : altitude 132040 G < 136*178353-132040
  hits : ∀ z ∈ fam.labels, let P := (fam.g z).map ρ
    24 * eval (state P) F = last P * eval (state P) G

theorem exists_equation (ρ : K →+* k) (fam : Family) (fit : Fits fam 132040) :
    ∃ F G, Result ρ fam F G := by
  obtain ⟨F,hF,G,hG,ne,hit⟩ := interpolate (grid ρ) (word ρ fam) IRSProfile.card_index
  obtain ⟨hf,ha⟩ := (physical_iff (by decide : 0 < 136*178353-0)).mp (FourthLeft.collect_physical hF)
  obtain ⟨hg,hb⟩ := (physical_iff (by decide : 0 < 136*178353-132040)).mp (FourthRight.collect_physical hG)
  exact ⟨F,G,ne,full_box.mp (box_mono le_rfl le_rfl (by decide : 22 ≤ 80) hf),
    full_box.mp (box_mono le_rfl le_rfl (by decide : 21 ≤ 76) hg),
    ha,hb,fun _ hz => vanishing ρ fam fit ha hb hit hz⟩
end Aster71.Contact.JointSeed.Fourth
end
end AgMerge_FourthEquation

section AgMerge_FourthMotion
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed.Fourth
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {F G : MvPolynomial Coord E} {x : Coord → E} {w : Coord → ℕ}
  {T : Finset K} {f : Family} {ι : K →+* E} {u : E}
  {j : K → Coord → E} {B : Box Coord}
  {a b c s v l m n : ℕ}

def dir (F G : MvPolynomial Coord E) (i : Coord) :=
  if i = 3 then 24 * F else G * after 3 i

def engine (d : Derivation ℤ E E) (F G : MvPolynomial Coord E) : Motion E Coord where
  D := G * G
  R := dr d G (dir F G) G + dr d G (dir F G) G
  v := fun i => G * dir F G i
  value := 0

theorem small (d : Derivation ℤ E E) (hG : WeightCap w a G)
    (hF : WeightCap w (w 3 + b) F) (hab : a ≤ b) (h : a+b ≤ c) (hc : w 0 ≤ c)
    (hw : ∀ i, WeightCap w (w i + (b-a)) (after 3 i : MvPolynomial Coord E)) :
    (engine d F G).Small w c := by
  have hd (i) : WeightCap w (w i + b) (dir F G i) := by
    unfold dir
    split
    · subst i
      simpa only [zero_add,map_ofNat] using ((WeightCap.const (w:=w) (24:E)).mul hF)
    exact (hG.mul (hw i)).mono (by omega)
  have he := dr_cap d G (dir F G) (hG.mono hab) hd hG
  exact ⟨(hG.mul hG).mono (by omega),(he.add he).mono h,
    fun i => (hG.mul (hd i)).mono (by omega),hc⟩

theorem regular (h : Aligned d x 3) (hn : eval x G ≠ 0)
    (he : 24 * eval x F = eval x G * d (x 3)) : (engine d F G).Regular d x := by
  have hv (i : Coord) : eval x (dir F G i) = eval x G * d (x i) := by
    unfold dir
    split
    · subst i
      rw [eval_mul,map_ofNat,he]
    rename_i hi
    have hh := h.trimmed i hi
    rw [freeze_full] at hh
    rw [eval_mul,hh]
  refine ⟨?_,?_,?_⟩
  · exact show eval x (G*G) ≠ 0 by rw [map_mul];exact mul_ne_zero hn hn
  · simp only [engine,eval_add,dr_eval d _ _ x hv,eval_mul,Derivation.leibniz,smul_eq_mul]
  intro i
  simp only [engine,eval_mul,hv,mul_assoc]

structure Bounds (F G : MvPolynomial Coord E) : Prop where
  first : WeightCap (fun _ => 1) 183 F
  next : WeightCap Fin.val 80 F
  lead : WeightCap (fun _ => 1) 182 G
  endCap : WeightCap Fin.val 76 G

theorem Bounds.one (h : Bounds F G) (d : Derivation ℤ E E) (hb : 364 ≤ s) :
    (engine d F G).Small (fun _ => 1) s :=
  small d (a:=182) (b:=182) h.lead h.first le_rfl hb (by omega) (after_one 3)

theorem Bounds.idx (h : Bounds F G) (d : Derivation ℤ E E) (hb : 153 ≤ v) :
    (engine d F G).Small Fin.val v :=
  small d (a:=76) (b:=77) h.endCap h.next (by decide) hb
    ((show (0:Coord).val ≤ 153 by decide).trans hb) (after_index 3)

theorem Bounds.stream (h : Bounds F G) (hj : JetData f ι u d j T 3 n)
    (hc : Speeds B l s v) (hs : 364 ≤ s) (hv : 153 ≤ v)
    (hn : ∀ z ∈ T, eval (j z) G ≠ 0)
    (he : ∀ z ∈ T, 24 * eval (j z) F = eval (j z) G * d (j z 3)) :
    OnCurve f ι u j T B l n (engine d F G).D ((engine d F G).flow d) :=
  (engine d F G).onCurve (d:=d) (fun z hz => regular (hj.aligned z hz) (hn z hz) (he z hz))
    hj.init hj.constant hj.unit hj.char hj.fresh hj.inside hj.inj hc.pos
    (by rw [hc.first];exact h.one d hs) (by rw [hc.second];exact h.idx d hv)
    hc.horizontal hc.vertical

variable {basis : f.Basis} {r : Rate} {I₀ P : Ideal (MvPolynomial Coord E)}
theorem Bounds.allowed (h : Bounds F G) (hc : Speeds B l s v) (hs : 364 ≤ s)
    (hv : 153 ≤ v) : Allowed (B.chart E) G (1/(l:ℚ)) := by
  have hl := hc.pos
  refine ⟨l,1,hl,B.power (a:=s) (b:=v) ?_ ?_ hc.horizontal hc.vertical,?_⟩
  · rw [hc.first,one_mul]
    exact h.lead.mono (by omega)
  · rw [hc.second,one_mul]
    exact h.endCap.mono (by omega)
  rw [Nat.cast_one,mul_one_div,div_self (by positivity)]

theorem Bounds.curves [CharP E 2130706433] (h : Bounds F G)
    (hj : JetData f ι u d j T 3 n) (hc : Speeds B l s v)
    (hs : 364 ≤ s) (hv : 153 ≤ v) (hg : G ≠ 0)
    (he : ∀ z ∈ T, 24 * eval (j z) F = eval (j z) G * d (j z 3))
    (hr : r.Valid basis.d) (hn : 2*r.beta ≤ n) (hl : l ≤ r.c) :
    RateCap (B.chart E) I₀ T j (fun _ => 1) 1 ((r.c+1:ℚ)/l) := by
  intro P _ hp hd
  by_cases hG : G ∈ P
  · have hh := has_variable hp.ne_top hG hg
    let i := G.vars.max' hh
    have hi : i ∈ G.vars := max'_mem _ _
    have hlaw : Law G i 182 76 :=
      ⟨total_of_cap h.lead,h.endCap,fun _ ha => le_max' _ _ ha⟩
    exact (hj.sub (Subset.refl _) (by omega : i ≤ 3)).curve hlaw hi (by decide : 182 < 2130706433)
      hc (by omega) (by omega) hr hn hl P (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hG)) hp hd
  rw [←load_incident,add_div]
  let S := incident P T j
  have hi : S ⊆ T := incident_sub
  have hz : ∀ z ∈ S, j z ∈ zeroLocus E P := fun _ h => (mem_incident.mp h).2
  apply discard_one (hj.inj.mono hi) hp hd hG (h.allowed hc hs hv)
  let W := S.filter fun z => eval (j z) G ≠ 0
  have hw : W ⊆ S := filter_subset _ _
  have sub := hj.sub (hw.trans hi) (le_refl 3)
  have hc' := h.stream sub hc hs hv (fun z hz => (mem_filter.mp hz).2)
    (fun z hz => he z (hi (hw hz)))
  refine hc'.onPrime hr hn hl ?_ hp hd (fun z hz' => hz z (hw hz'))
  simpa only [Motion.flow,eval_X,engine] using sub.values

section
variable {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {ρ : K →+* k} {A Q : Form k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f

theorem Result.bounds (h : Result ρ f A Q) : Bounds (toE A) (toE Q) := by
  refine ⟨WeightCap.of_total ?_,?_,WeightCap.of_total ?_,?_⟩
  · rw [base_degree];exact h.left.1
  · have hh := h.left.2
    rw [←base_index (E:=E)] at hh
    exact fun a ha => (Finset.le_sup (f:=Finsupp.weight Fin.val) ha).trans hh
  · rw [base_degree];exact h.right.1
  · have hh := h.right.2
    rw [←base_index (E:=E)] at hh
    exact fun a ha => (Finset.le_sup (f:=Finsupp.weight Fin.val) ha).trans hh

theorem Result.law (h : Result ρ f A Q) (hd : NaturalDeriv k d) :
    ∀ z ∈ f.labels, 24 * eval (jets z) (toE A) = eval (jets z) (toE Q) * d (jets z 3) := by
  intro z hz
  let L := (f.g z).map ρ
  change 24 * eval (point E L) (toE A) = eval (point E L) (toE Q) *
      d (algebraMap (Polynomial k) E (state L 3))
  rw [read_field,read_field,hd,←map_ofNat (algebraMap (Polynomial k) E),
    ←map_mul,←map_mul]
  exact congrArg _ ((h.hits z hz).trans (mul_comm ..))
end
end Aster71.Contact.JointSeed.Fourth
end
end AgMerge_FourthMotion

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E} {δ : Derivation ℤ F F}
  {φ : MvPolynomial Coord E →+* F} {M N : Motion E Coord}
  {T : Finset K} {f : Family} {ι : K →+* E} {u : E}
  {j : K → Coord → E} {B : Box Coord}
  {s v l n y : ℕ} {a : ℚ} {P Q : Ideal (MvPolynomial Coord E)}

def Normal (d : Derivation ℤ E E) (M : Motion E Coord) :=
  M.differential d M.D = M.D * M.R

open Contact.JointSeed.Fourth in
theorem Contact.JointSeed.Fourth.engine_rate (d : Derivation ℤ E E)
    (U V : MvPolynomial Coord E) : Normal d (engine d U V) := by
  have he (P : MvPolynomial Coord E) :
      (engine d U V).differential d P = V * dr d V (dir U V) P := by
    unfold Motion.differential
    rw [dr_apply,dr_apply]
    simp only [engine,mul_add,mul_sum,mul_assoc]
  unfold Normal
  rw [he]
  simp only [engine,Derivation.leibniz,smul_eq_mul]
  ring

theorem Orbit.flow_eq (h : Orbit φ M d δ) (g : Orbit φ N d δ) (hv : M.value = N.value)
    (hc : ∀ i, i+1 < n → (i+1:E) ≠ 0) :
    unwind φ M.D (M.flow d) n = unwind φ N.D (N.flow d) n := by
  ext i
  by_cases hi : i < n
  · have hm := Horizontal.recurrence.mp (h.horizontal hc)
    have hn := Horizontal.recurrence.mp (g.horizontal hc)
    induction i with
    | zero =>
      rw [Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_zero_eq_eval_zero]
      rw [unwind_value _ _ _ hi,unwind_value _ _ _ hi,Motion.flow,Motion.flow,hv]
    | succ i ih =>
      have hh : (i+1:F) ≠ 0 := by
        simpa using (map_ne_zero_iff (φ.comp MvPolynomial.C) (RingHom.injective _)).mpr (hc i hi)
      apply mul_left_cancel₀ hh
      rw [← hm i (by omega),← hn i (by omega),ih (by omega)]
  simp only [unwind,Polynomial.ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hi)]

open Polynomial in
theorem Orbit.check_iff (h : Orbit φ M d δ) (g : Orbit φ N d δ) (hv : M.value = N.value)
    (hc : ∀ i, i+1 < n → (i+1:E) ≠ 0) (b : f.Basis) (ι : K →+* E) (u : E)
    (hy : b.d ≤ y) (hn : 2*y ≤ n) :
    φ (M.check d b ι u n y) = 0 ↔ φ (N.check d b ι u n y) = 0 := by
  have hh (L₁ : Motion E Coord) (hz : Orbit φ L₁ d δ) :
      Presents φ L₁.D (b.sourceL ι u L₁.D (L₁.flow d) n) (b.sourceR ι u L₁.D (L₁.flow d) n)
        ((translate ι u b.P).map (baseMap φ) -
          (translate ι u b.Q).map (baseMap φ) * unwind φ L₁.D (L₁.flow d) n)
        ((translate ι u b.R).map (baseMap φ) -
          (translate ι u b.S).map (baseMap φ) * unwind φ L₁.D (L₁.flow d) n) n :=
    ⟨hz.denom,defect_eval (fun _ => rfl) (unwind_coeff hz.denom (L₁.flow d)) _ _,
      defect_eval (fun _ => rfl) (unwind_coeff hz.denom (L₁.flow d)) _ _⟩
  have he : y+b.d+(y-b.d) ≤ n := by omega
  unfold Motion.check
  rw [(hh M h).square_zero he,(hh N g).square_zero he,h.flow_eq g hv hc]

def Parallel (d : Derivation ℤ E E) (P : Ideal (MvPolynomial Coord E)) (M N : Motion E Coord) :=
  ∀ A, N.D * M.differential d A - M.D * N.differential d A ∈ P

theorem Parallel.tangent (h : Parallel d P M N) (hp : Q.IsPrime) (hle : P ≤ Q)
    (hm : M.D ∉ Q) (ht : Tangent (M.differential d) Q) : Tangent (N.differential d) Q := by
  intro A hA
  have hh : M.D * N.differential d A ∈ Q := by
    have := Q.sub_mem (Q.mul_mem_left N.D (ht A hA)) (hle (h A))
    simpa only [sub_sub_cancel] using this
  exact (hp.mem_or_mem hh).resolve_left hm

theorem Parallel.check (h : Parallel d P M N) (hp : Q.IsPrime) (hle : P ≤ Q)
    (hm : M.D ∉ Q) (hn : N.D ∉ Q) (ht : Tangent (M.differential d) Q)
    (hM : Normal d M) (hN : Normal d N) (hv : M.value = N.value)
    (hc : ∀ i, i+1 < n → (i+1:E) ≠ 0) (b : f.Basis) (ι : K →+* E) (u : E)
    (hy : b.d ≤ y) (hlen : 2*y ≤ n) :
    M.check d b ι u n y ∈ Q ↔ N.check d b ι u n y ∈ Q := by
  obtain ⟨F,inst,φ,rfl,hh⟩ := fraction_point Q hp
  have hm' : φ M.D ≠ 0 := hm
  obtain ⟨δ,hδ⟩ := Orbit.exists_orbit hh ht hm' (by rw [show M.differential d M.D = M.D * M.R from hM,map_mul])
  have he (A : MvPolynomial Coord E) : φ (N.differential d A) = φ N.D * δ (φ A) := by
    have h₀ := RingHom.mem_ker.mp (hle (h A))
    rw [map_sub,map_mul,map_mul,hδ.coeff,sub_eq_zero,mul_left_comm] at h₀
    exact mul_left_cancel₀ hm' h₀.symm
  have hn' : φ N.D ≠ 0 := hn
  have hg : Orbit φ N d δ := by
    refine ⟨he,hn',mul_left_cancel₀ hn' ?_⟩
    rw [← he, show N.differential d N.D = N.D * N.R from hN, map_mul]
  exact hδ.check_iff hg hv hc b ι u hy hlen

theorem Heavy.parallel (h : Heavy B P T j s v l a 49000) (hs : Speeds B l s v)
    (hu : s ≤ 456) (hM : M.Small B.S s) (hN : N.Small B.S 456)
    (hm : ∀ z ∈ T, M.Regular d (j z)) (hn : ∀ z ∈ T, N.Regular d (j z)) :
    Parallel d P M N := by
  rw [hs.first] at hM hN
  have hh (i : Coord) : N.D * M.v i - M.D * N.v i ∈ P := by
    refine h.contains (hs.ordinary_charge _) (t:=1) (by decide) ?_ ?_
    · have h₀ := total_of_cap (hN.denom.mul (hM.velocity i))
      have h₁ := total_of_cap (hM.denom.mul (hN.velocity i))
      have h₂ := (totalDegree_sub ..).trans (max_le_max h₀ h₁)
      omega
    intro z hz
    rw [thick_one,aeval_eq_eval,map_sub,map_mul,map_mul,(hm z hz).velocity,(hn z hz).velocity,
      mul_left_comm,sub_self]
  intro A
  unfold Motion.differential
  rw [dr_apply,dr_apply,mul_add,mul_add,mul_sum,mul_sum,mul_left_comm N.D M.D,
    add_sub_add_left_eq_sub,← sum_sub_distrib]
  apply Ideal.sum_mem
  intro i _
  rw [← mul_assoc,← mul_assoc,← sub_mul]
  exact Ideal.mul_mem_right _ _ (hh i)

end Aster71
end

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {n p : ℕ}
  {P : Ideal (MvPolynomial Coord E)} {H F Q : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {B : Box Coord} {s v l r : ℕ} {c : ℚ} {J : Type}
  {T : Finset J} {u : J → Coord → E}
theorem Heavy.fast_tangent [CharP E p] [Infinite E]
    (h : Heavy B P T u s v l c r) (hs : Speeds B l s v) (hc : Controlled B D T u s v)
    (hp : 17000 < p) (hr : 49000 ≤ r)
    (hH : H ∈ P) (hH' : pderiv 3 H ∉ P) (hb : H.totalDegree ≤ 229)
    (haux : ∀ Q ∈ P, Prime Q → Q ∣ H → pderiv 3 Q ∉ P →
      ∃ F, F ∉ Ideal.span {Q} ∧ F.totalDegree ≤ 7652 ∧ ∀ z ∈ T, eval (u z) F = 0) :
    Tangent D P := by
  have ht := h.impose hs hc (F:=H) (n:=17000)
    (fun z hz => by rw [←aeval_eq_eval]; exact h.sites z hz H hH) (by omega)
  obtain ⟨Q,hq,hq',hd,hq₁,hq₂⟩ := regular_factor h.prime hH hH' ht
  have h₀ : H ≠ 0 := by rintro rfl; exact hH' (by simp)
  have hb' := (totalDegree_le_of_dvd_of_isDomain hd h₀).trans hb
  by_cases he : affineDegree P ≤ 106
  · apply Tangent.low h.prime h.dim_eq hq' hq hq₁ hq₂ hp (by omega)
    intro F hf hf'
    have hl : F.totalDegree ≤ 106 := by exact_mod_cast hf'.trans he
    exact h.impose hs hc (fun z hz => by rw [←aeval_eq_eval]; exact h.sites z hz F hf) (by omega)
  obtain ⟨F,hf,hf',hfv⟩ := haux Q hq hq' hd hq₁
  have t := h.impose hs hc hfv (n:=17000) (by omega)
  apply Tangent.test h.prime h.dim_eq hq' hf hq₂ t hp
  have h₁ : (Q.totalDegree:ℚ) ≤ 229 := by exact_mod_cast hb'
  have h₂ : (F.totalDegree:ℚ) ≤ 7652 := by exact_mod_cast hf'
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  norm_num
  linarith only [h₃,he]

end Aster71
end

set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

variable {M : Motion E Coord} {R : MvPolynomial Coord E} {c : ℚ} {m : ℕ}

theorem Heavy.fast_implies_tangent [CharP E p] [Infinite E]
    (h : Heavy B P T j s v l c m) (hs : Speeds B l s v) (hp : 17000 < p)
    (hr : 49000 ≤ m)
    {M : Motion E Coord} (hQ : Law Q 3 b w)
    (h₁ : M.Small B.S s) (h₂ : M.Small B.T v) (hx : ∀ z ∈ T, M.Regular d (j z))
    (hH : Q ∈ P) (hH' : pderiv 3 Q ∉ P) (bmax : b ≤ 229)
    (hR : R ∈ P) (hR' : Prime R) (hR'' : R.totalDegree ≤ 229)
    (haux : ∃ F, F ∉ Ideal.span {R} ∧ F.totalDegree ≤ 7652 ∧
      ∀ z ∈ T, eval (j z) F = 0) :
    Tangent (M.differential d) P := by
  refine h.fast_tangent hs (Motion.controlled h₁ h₂ hx) hp hr hH hH'
    (hQ.ordinary.trans bmax) ?_
  intro F _ hF _ _
  by_cases hd : F ∣ R
  · obtain ⟨L,hL,hL',hs⟩ := haux
    have hd' : R ∣ F := (hF.irreducible.associated_of_dvd hR'.irreducible hd).symm.dvd
    exact ⟨L,fun he => hL (Ideal.mem_span_singleton.mpr (hd'.trans
      (Ideal.mem_span_singleton.mp he))),hL',hs⟩
  exact ⟨R,fun he => hd (Ideal.mem_span_singleton.mp he),hR''.trans (by decide),
    fun z hz => by rw [←aeval_eq_eval];exact h.sites z hz R hR⟩

end Aster71
end
