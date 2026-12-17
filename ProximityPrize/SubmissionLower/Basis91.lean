import ProximityPrize.SubmissionLower.Gather80
import ProximityPrize.SubmissionLower.Layer89Ledger
import ProximityPrize.SubmissionLower.R6960ExceptionalStage
import ProximityPrize.SubmissionLower.Band78_ShaveS2Weighted
/- Generic lemmas and bank data adapted from gunjoh001, Apache-2.0,
submission 8991a39f-a753-47cb-aeb3-6ecbe7f1583e. -/

set_option autoImplicit true
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Finset Polynomial
open _root_.Lower6960 _root_.Research6969 Research6966
open K1 (I K p)
open K1_14 (L Shape Jet Seeds Equation FX jetAt seedHasse)
open K1_14_1 (PoleData CRTLift)
open K1_14_2 (Ambient toJet jetMarkHom OnJet UsesSeed)
open K1_14_2_2 (RowCaps Active dual orderOn FixedPart fixedOn Fits mass mass_mono sectionDegree
  sum_union_le ordinateIncl ODECaps CutCover weight dot emptyCut joinCuts joinCuts_cost sum_dot)
open K1_14_2_2_2 (ordinaryBudget ordinate_eq length_le_mass)
open K1_14_2_2R (chainCompatible)
open K1_14_3 (NoMovingCommon)
open DifferentialContact (Native)
open P1_7_4 (degreeVector introWeight)
open P1_7_4_1 (SectionGeometry IntroFactors factorDegree factorMass factorMass_mono factorTariff
  weightedDegree own_J_le_B own_caps irreducible_cut caps_iff hasse_power factorDegree_dvd factorDegree_pow)
open scoped Classical BigOperators
open K1_14_3_2 (ProperPair)
open K1_14_2_2_2 (residualBudget)
open P0_10R_1 (section_bound component_height)
open K1_14_2_2_4 (pairCap)
open K1_14_2_2_2_1 (divisor_caps)
namespace Band78A1.C10
abbrev ClassCover := Finset (Ideal Ambient) × (Fin 3 → ℕ)
abbrev ClassData := (Fin 3 → ℕ) × ℕ × ℕ

/-- Mass bound of a class with degree vector `d` cut by a row of shape `s`. -/
def classMass (s : Shape) (d : Fin 3 → ℕ) (k : Fin 4) : ℕ :=
  ∑ j, introWeight s k j * d j

/-- Mass bound of the terminal class (cut by the stage-0 moving row, or ordinary). -/
def terminalMass (t : Shape) (d : Fin 3 → ℕ) (k : Fin 4) : ℕ :=
  classMass t d k + ordinaryBudget (d 2) (d 0) k
theorem tariff_sum (s : Shape) (k : Fin 4) (D : Finset Jet) :
    ∑ f ∈ D, factorTariff s k f = classMass s (fun j => factorMass D j) k := by
  have h := P1_7_4_1.weighted_factors (fun j => introWeight s k j) D
  unfold weightedDegree at h
  simpa only [classMass, factorTariff] using h.symm
def unionAll : List ClassCover → Finset (Ideal Ambient)
  | [] => ∅
  | c :: cs => c.1 ∪ unionAll cs

end Band78A1.C10
namespace Band78A1.Early80
open Band78A1.C10
abbrev Vec := Fin 4 → ℕ
def add (u v : Vec) : Vec := fun k => u k + v k
def dom (u v : Vec) : Prop := ∀ k, u k ≤ v k
instance (x y : Vec) : Decidable (dom x y) := by unfold dom; infer_instance
theorem add_dot (u v w : Vec) : dot (add u v) w = dot u w + dot v w := by
  simp [dot,add,add_mul,sum_add_distrib]
theorem dom_dot {u v : Vec} (d : dom u v) (w : Vec) : dot u w ≤ dot v w :=
  sum_le_sum fun k _ => Nat.mul_le_mul_right _ (d k)
theorem dot_dom {u v : Vec} (d : dom u v) (w : Vec) : dot w u ≤ dot w v :=
  sum_le_sum fun k _ => Nat.mul_le_mul_left _ (d k)
def normalFee (s : Shape) (a h : ℕ) : Vec := fun k =>
  (a+1)*weight s 0 k + h*weight s 1 k + weight s 2 k
def d4 (u v : Vec) : ℕ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3
theorem d4_eq (u v : Vec) : d4 u v = dot u v := by simp [dot,Fin.sum_univ_four,d4,add_assoc]
def le4 (u v : Vec) : Bool :=
  Nat.ble (u 0) (v 0) && Nat.ble (u 1) (v 1) && Nat.ble (u 2) (v 2) && Nat.ble (u 3) (v 3)
theorem le4_ok {u v : Vec} (h : le4 u v = true) : dom u v := by
  simp only [le4,Bool.and_eq_true,Nat.ble_eq] at h
  intro k
  fin_cases k
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

def ratedCheck (s : Shape) (cap W : Vec) (a h : ℕ) : Bool :=
  Nat.ble a 2130706432 && Nat.ble (d4 (weight s 0) cap) a && le4 (normalFee s a h) W
abbrev Trip := Fin 3 → ℕ
def mul3 (v d : Trip) := ∑ j, v j * d j
def project (W : Vec) (s : Shape) : Trip := fun j => ∑ k, W k * introWeight s k j
theorem project_eq (W : Vec) (s : Shape) (d : Trip) :
    dot W (classMass s d) = mul3 (project W s) d := by
  simp only [dot,classMass,mul3,project,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm
def max3 (v w : Trip) : Trip := fun j => max (v j) (w j)
def delta (v w : Trip) : Trip := fun j => v j - w j
theorem step3 (v w cap d r tot : Trip) (bound : ∀ j, tot j ≤ cap j)
    (split : ∀ j, d j + r j = tot j) :
    mul3 v d + mul3 (max3 v w) r ≤ mul3 (delta v w) cap + mul3 w tot := by
  unfold mul3
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have hm := Nat.mul_le_mul_left ((delta v w) j) (bound j)
  have hd : v j ≤ max3 v w j := le_max_left .. 
  have eq : max3 v w j = delta v w j + w j := by unfold delta max3;omega
  calc
    _ ≤ max3 v w j * (d j + r j) := by rw [mul_add];exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hd) _
    _ = delta v w j * tot j + w j * tot j := by rw [split j,eq,add_mul]
    _ ≤ _ := Nat.add_le_add_right hm _
theorem dot_add (u v w : Vec) : dot u (add v w) = dot u v + dot u w := by simp [dot,add,mul_add,sum_add_distrib]
theorem class_le (s : Shape) {d c : Trip} (le : ∀ j,d j ≤ c j) :
    dom (classMass s d) (classMass s c) :=
  fun _ => sum_le_sum fun j _ => Nat.mul_le_mul_left _ (le j)
theorem ord_le {d c : Trip} (le : ∀ j,d j ≤ c j) :
    dom (ordinaryBudget (d 2) (d 0)) (ordinaryBudget (c 2) (c 0)) := by
  intro k
  fin_cases k
  · exact le 0
  · exact le 2
  · exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (le 2)) (le 0)
  · exact Nat.mul_le_mul (le 2) (le 2)

theorem traced_cover {P Q : Jet} (hp : ProperPair P Q) {s t : Shape}
    (hs : s.J ≤ s.B) (ht : t.J ≤ t.B) (hP : RowCaps P s) (hQ : RowCaps Q t) :
    ∃ S : Finset (Ideal Ambient), SectionGeometry S ∧ (∀ I ∈ S, toJet P ∈ I ∧ toJet Q ∈ I) ∧ Fits S (residualBudget s t) ∧
      ∀ z R, jetAt P z R = 0 → jetAt Q z R = 0 → ∃ I ∈ S, OnJet I z R := by
  obtain ⟨S, hS, hcover⟩ := K1_14_2_2_2_3.proof _ _ hp
  obtain ⟨hfinite, hfits⟩ := section_bound _ _ hp s t hs ht hP hQ S hS
  refine ⟨S, ?_, fun I m => (hS I m).2.2, hfits, hcover⟩
  intro I hI
  obtain ⟨hprime, hdim, hrow, hcut⟩ := hS I hI
  exact ⟨hprime, hdim, component_height hp hprime hdim hrow hcut, hfinite I hI⟩
theorem trace_collect (W : Ideal Ambient → Prop) {α : Type*} (D : Finset α)
    (budget : α → Fin 4 → ℕ) (T : α → K → (Polynomial K) → Prop)
    (h : ∀ d ∈ D, ∃ S : Finset (Ideal Ambient), SectionGeometry S ∧ Fits S (budget d) ∧ (∀ I ∈ S, W I) ∧
      ∀ z R, T d z R → ∃ I ∈ S, OnJet I z R) :
    ∃ S : Finset (Ideal Ambient), SectionGeometry S ∧ Fits S (fun k => ∑ d ∈ D, budget d k) ∧ (∀ I ∈ S, W I) ∧
      ∀ d ∈ D, ∀ z R, T d z R → ∃ I ∈ S, OnJet I z R := by
  classical
  let C (d : α) := if hd : d ∈ D then Classical.choose (h d hd) else ∅
  have hC (d : α) (hd : d ∈ D) :
      SectionGeometry (C d) ∧ Fits (C d) (budget d) ∧ (∀ I ∈ C d, W I) ∧
      ∀ z R, T d z R → ∃ I ∈ C d, OnJet I z R := by
    simpa only [C, dite_eq_left hd] using Classical.choose_spec (h d hd)
  refine ⟨D.biUnion C, ?_, ?_, ?_, ?_⟩
  · intro I hI
    obtain ⟨d, hd, hi⟩ := Finset.mem_biUnion.mp hI
    exact (hC d hd).1 I hi
  · intro k
    exact (K1_14_2_2.sum_biUnion_le D C (fun I => sectionDegree I k)).trans
      (Finset.sum_le_sum fun d hd => (hC d hd).2.1 k)
  · intro I hI
    obtain ⟨d, hd, hi⟩ := Finset.mem_biUnion.mp hI
    exact (hC d hd).2.2.1 I hi
  · intro d hd z R hr
    obtain ⟨I, hI, hone⟩ := (hC d hd).2.2.2 z R hr
    exact ⟨I, Finset.mem_biUnion.mpr ⟨d, hd, hI⟩, hone⟩

def Included (s t : Shape) : Prop := ∀ j, degreeVector s j ≤ degreeVector t j
theorem enlarge {s t : Shape} (h : Included s t) {Xr : Jet} (c : RowCaps Xr s) : RowCaps Xr t :=
  (caps_iff Xr t).mpr (fun j => ((caps_iff Xr s).mp c j).trans (h j))

structure System (S : Finset (Ideal Ambient)) (t : Shape) : Prop where
  avoids : ∀ G : Jet, Irreducible G →
    ∃ Q : Jet, RowCaps Q t ∧ (∀ I ∈ S, toJet Q ∈ I) ∧ ¬ G ∣ Q
  nonzero : ∃ Q : Jet, RowCaps Q t ∧ (∀ I ∈ S, toJet Q ∈ I) ∧ Q ≠ 0

theorem System.single {S : Finset (Ideal Ambient)} {t : Shape} (sys : System S t)
    (jt : t.J ≤ t.B) {I : Ideal Ambient} (m : I ∈ S) (act : Active I)
    {G : Jet} (ir : Irreducible G) (onG : toJet G ∈ I)
    {s : Shape} (js : s.J ≤ s.B) (c : RowCaps G s) :
    ∀ k, sectionDegree I k ≤ pairCap s t k := by
  obtain ⟨Q,qc,onQ,d⟩ := sys.avoids G ir
  have pr := irreducible_cut ir d
  intro k
  have h := P1_7_4_2.sections G Q s t {I} k 1 pr.left_ne pr.right_ne
    (K1_14_2_2R.toJet_relPrime_of_properPair pr) js jt c qc (by decide) (by
      intro J hJ
      have eq : J = I := mem_singleton.mp hJ
      subst J
      refine ⟨act,fun _ => ?_⟩
      have a : orderOn I G 1 := ⟨1, act.prime.one_notMem, by
        rw [one_mul,pow_one];exact Submodule.mem_sup_left onG⟩
      have b : orderOn I Q 1 := ⟨1, act.prime.one_notMem, by
        rw [one_mul,pow_one];exact Submodule.mem_sup_left (onQ I m)⟩
      simpa using K1_14_2_2_4_4.proof G Q _ act 1 (by decide) a b)
  simpa [mass] using h

theorem System.dual_bound {S : Finset (Ideal Ambient)} {t : Shape} (sys : System S t)
    (jt : t.J ≤ t.B) {P : Jet} {s : Shape} (pn : P ≠ 0) (c : RowCaps P s)
    (js : s.J ≤ s.B) {n : ℕ} (pos : 0 < n)
    (live : ∀ I ∈ S, Active I ∧ dual I ∧ orderOn I P n) :
    ∀ k, n * mass S k ≤ pairCap s t k :=
  Tight80.gather pos pn c js jt live (fun G ir _ => sys.avoids G ir) sys.nonzero

open Tight80
set_option maxSynthPendingDepth 10

theorem two_orders {I : Ideal Ambient} (act : Active I)
    {P V : Jet} {s v : Shape} (nz : P ≠ 0) (cap : RowCaps P s) (jb : s.J ≤ s.B)
    (small : s.U < K1.p) (A : FixedPart P s) (clean : ¬ fixedOn A.equation I)
    (vn : V ≠ 0) (vc : RowCaps V v) (vj : v.J ≤ v.B) (vs : v.U < K1.p)
    {r e : ℕ} (rs : r+e < K1.p) (nat : Native I (r+1) P) (nV : Native I (r+e+1) V) :
    (∃ f : Jet, Irreducible f ∧ toJet f ∈ I ∧
      ∀ j, (e+1)*factorDegree f j ≤ degreeVector v j) ∨
    (∀ k, wt I (r+1) * sectionDegree I k ≤ pairCap s v k) := by
  obtain ⟨R,U,eq,out,inside⟩ := splitRow act P nz
  have nr : R ≠ 0 := fun h => nz (by rw [eq,h,mul_zero])
  have cr := divisor_caps nz cap (show R ∣ P from ⟨U,eq.trans (mul_comm ..)⟩)
  have native : Native I (r+1) R :=
    DifferentialContact.native_strip act.prime _ out (eq ▸ nat)
  by_cases low : ∃ f : Jet, Irreducible f ∧ toJet f ∈ I ∧
      ∀ j, (e+1)*factorDegree f j ≤ degreeVector v j
  · exact Or.inl low
  right
  have rr := Rank80.order_all act cr small (show r < K1.p by omega) native
  have vv : V ∈ space act v (r+1) :=
    ⟨vc,Rank80.order_all act vc vs (by omega) (fun w hw => nV w (by omega))⟩
  obtain ⟨Q,hQ,nq,avoid⟩ := choose_proper R nr (space act v (r+1)) ⟨V,vv,vn⟩ (by
    intro G irr div
    have mem := inside G irr div
    have seed : UsesSeed G := by
      by_contra hn
      obtain ⟨g,hg⟩ := K1_14_3R.fixed_of_no_seed G hn
      have dg := div.trans (show R ∣ P from ⟨U,eq.trans (mul_comm ..)⟩)
      rw [A.factorization] at dg
      rcases irr.prime.dvd_or_dvd dg with dl | dr
      · exact clean (I.mem_of_dvd (map_dvd toJet dl) mem)
      · rw [←hg] at irr dr
        exact A.stripped g irr dr
    by_contra none
    have leaves (i : Fin 2) (a : ℕ) (ha : a ≤ e) : G ∣ seedHasse i a V := by
      by_contra nd
      have cc := P1_7_4_1_2.proof v V vc i a
      exact none ⟨_,⟨cc,Rank80.order_all act cc vs (by omega)
        (fun w hw => Cheap80.lowered act rs nV i a (by omega) w (by omega))⟩,nd⟩
    have pw := hasse_power irr seed vn vc vs leaves
    apply low
    refine ⟨G,irr,mem,?_⟩
    intro j
    have h := (factorDegree_dvd vn pw j).trans ((caps_iff V v).mp vc j)
    rwa [factorDegree_pow irr.ne_zero] at h)
  have prop : ProperPair R Q := ⟨nr,nq,avoid⟩
  intro k
  have pos : 0 < wt I (r+1) := by unfold wt;split <;> positivity
  have bound := P1_7_4_2.sections R Q s v {I} k _ nr nq
    (K1_14_2_2R.toJet_relPrime_of_properPair prop) jb vj cr hQ.1 pos (by
      intro J mem
      obtain rfl := Finset.mem_singleton.mp mem
      refine ⟨act,fun _ => ?_⟩
      simpa only [wt] using K1_14_2_2_4_4.proof R Q _ act (r+1) (Nat.succ_pos _) rr hQ.2)
  simpa only [K1_14_2_2.mass,Finset.sum_singleton] using bound

theorem System.point {S : Finset (Ideal Ambient)} {t : Shape} (sys : System S t)
    (jt : t.J ≤ t.B) {I : Ideal Ambient} (m : I ∈ S) (act : Active I)
    {P V : Jet} {s v : Shape} (nz : P ≠ 0) (cap : RowCaps P s) (jb : s.J ≤ s.B)
    (small : s.U < K1.p) (A : FixedPart P s) (clean : ¬ fixedOn A.equation I)
    (vn : V ≠ 0) (vc : RowCaps V v) (vj : v.J ≤ v.B) (vs : v.U < K1.p)
    {r e : ℕ} (rs : r+e < K1.p) (nat : Native I (r+1) P) (nV : Native I (r+e+1) V)
    (u : Shape) (ju : u.J ≤ u.B) (fit : ∀ j, degreeVector v j / (e+1) ≤ degreeVector u j) :
    ∀ k, sectionDegree I k ≤ max (pairCap u t k) (pairCap s v k / (r+1)) := by
  rcases two_orders act nz cap jb small A clean vn vc vj vs rs nat nV with ⟨f,irr,hf,c⟩|h
  · have hu : RowCaps f u := (caps_iff f u).mpr (fun j =>
      ((Nat.le_div_iff_mul_le (Nat.succ_pos e)).mpr (by rw [Nat.mul_comm];exact c j)).trans (fit j))
    exact fun k => (sys.single jt m act irr hf ju hu k).trans (le_max_left ..)
  · intro k
    have d : r+1 ≤ wt I (r+1) := by
      unfold wt;split
      · rw [sq];exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      · exact le_rfl
    apply le_trans _ (le_max_right ..)
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos _), Nat.mul_comm]
    exact (Nat.mul_le_mul_right _ d).trans (h k)


end Band78A1.Early80

namespace Koala6978.Band78A1.WideShrink
theorem axis_root_cut88 {J : Ideal Ambient} (active : Active J) (dualJ : dual J)
    {r n k : ℕ} (small : r < K1.p) (fit : r + 1 ≤ k * n)
    {P H : Jet} {s t : Shape}
    (cp : RowCaps P s) (ch : RowCaps H t) (np : P ≠ 0) (slope : 1 ≤ s.J) :
    (orderOn J P (r+1) ∧ orderOn J (H ^ k) (r+1) ∧ chainCompatible P (H ^ k) J) ∨
      ∃ C : Jet, (RowCaps C s ∨ RowCaps C t) ∧ toJet C ∉ J ∧
        ∀ z S, OnJet J z S →
          Native (RingHom.ker (jetMarkHom z S)) (r+1) P →
          Native (RingHom.ker (jetMarkHom z S)) n H → jetAt C z S = 0 := by
  classical
  by_cases p : Native J (r+1) P
  · by_cases q : Native J n H
    · have qk : Native J (r+1) (H ^ k) := DifferentialContact.native_power q fit
      by_cases compat : chainCompatible P (H ^ k) J
      · exact Or.inl ⟨HelperPrefix.dual_order_of_tests active dualJ P r small
            (fun w hw => p w (Nat.lt_succ_of_le hw)),
          HelperPrefix.dual_order_of_tests active dualJ (H ^ k) r small
            (fun w hw => qk w (Nat.lt_succ_of_le hw)), compat⟩
      · unfold chainCompatible at compat
        push Not at compat
        obtain ⟨f, _, _, divP, _, mem, g, a, clear, proper⟩ := compat
        refine Or.inr ⟨K1_14_3R.chainCutter g,
          Or.inl (K1_14_3R.chainCutter_caps_of_dvd np cp slope divP clear), proper, ?_⟩
        intro z S on _ _
        apply K1_14_3R.chainCutter_zero clear
        have hz := RingHom.mem_ker.mp (on mem)
        simpa only [K1_14_2.eval_toJet, jetAt, eval₂_C, coe_eval₂RingHom, K1_14.atMark] using hz
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
        rcases n with _ | m
        · exact absurd (fun w hw => absurd hw (Nat.not_lt_zero _)) q
        · exact ⟨m, rfl⟩
      obtain ⟨C, cap, out, zero⟩ := PrefixStage.failed_contact ch q
      exact Or.inr ⟨C, Or.inr cap, out, fun z S _ _ hq => zero z S hq⟩
  · obtain ⟨C, cap, out, zero⟩ := PrefixStage.failed_contact cp p
    exact Or.inr ⟨C, Or.inl cap, out, fun z S _ hp _ => zero z S hp⟩


end Koala6978.Band78A1.WideShrink
namespace Koala6978.Band78A1.Wide
open Koala6978.ShaveS2Core (axisRowMap axisRowMap_caps)
theorem axis_cap86 {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {s : Shape} {W : ℕ} {b : Fin 2 → ℕ} {P : Jet}
    (hP : P ∈ KoalaRect.rectEvaluated Crt word s W b) (ax : Fin 2) :
    (axisRowMap ax P).degreeOf 0 ≤ b ax :=
  (axisRowMap_caps ax P (u := b ax) (J := P.natDegree)
    (fun j i => KoalaRect.rectEvaluated_axis Crt word hP j i ax) le_rfl).1


end Koala6978.Band78A1.Wide
namespace Layer89
variable {P H : Jet} {q : ℕ}
def boost (i:Fin 25):Prop:=i.val∈[8,11,20,21,22,23,24]
instance (i:Fin 25):Decidable (boost i):=by unfold boost;infer_instance
theorem lower_moving (ok:NoMovingCommon P (H^q)) (pos:0<q):NoMovingCommon P H:=by
  intro f ir dv hd
  exact ok f ir dv (hd.trans (dvd_pow_self _ pos.ne'))

end Layer89
end
