import ProximityPrize.SubmissionBinaryLower.ZeroMiddleHybridNativeAffine6407
import ProximityPrize.SubmissionBinaryLower.ExteriorAffinePrice6411
import ProximityPrize.SubmissionBinaryLower.ExteriorZeroModel6411
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6402HardFactor B6402PrimarySystem B6402MixedDegree B6407NativeLabelAssembly B6407NativePlace
open B6407GateOrdinary (count same_counts)
open B6407GradedShear B6407MixedGradedShear
open B6407ScaledShearPullback B6407HomogeneousShear
open B6407MixedTotal (regular three)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 20000
set_option maxRecDepth 800
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem regular2_le {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    (regular f).card≤count f.k 2 := by
  classical
  unfold regular count
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hu,hok⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hu,hok.1⟩

private theorem regular_two_cast (r E n0 n1 n2 n3 : ℕ)
    (h : r+E=n2) (p : n0+n1+n2+n3=2097152) :
    (r:ℤ)=2097152-(n0:ℤ)-n1-n3-E := by omega

private theorem six_ext (a b : Fin 6 → ℤ)
    (h0 : a 0=b 0) (h1 : a 1=b 1) (h2 : a 2=b 2)
    (h3 : a 3=b 3) (h4 : a 4=b 4) (h5 : a 5=b 5) : a=b := by
  funext c
  fin_cases c <;> assumption

private theorem profile_count_ext (n : Fin 6 → ℕ) (a : Profile)
    (h0 : (n 0:ℤ)=a.n0) (h1 : (n 1:ℤ)=a.n1-a.e1) (h2 : (n 2:ℤ)=a.e1)
    (h3 : (n 3:ℤ)=2097152-a.n0-a.n1-a.n3-a.e2) (h4 : (n 4:ℤ)=a.e2)
    (h5 : (n 5:ℤ)=a.n3) :
    (fun c => (n c:ℤ))=a.counts :=
  six_ext (fun c => (n c:ℤ)) a.counts h0 h1 h2 h3 h4 h5

attribute [local irreducible] classCount

private theorem counts_native {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (cap : ∀ i,f.k i≤3) (tau : ℕ) :
    (fun c => (classCount f c:ℤ))=(nativeProfile d tau).counts := by
  obtain ⟨a₀,a₁,a₂,a₃⟩ := same_counts d cap
  obtain ⟨c₀,c₁,c₂,c₃,c₄,c₅⟩ := class_counts f cap
  have cOne := c₁.trans (B6407LowTangent.regular_one_count f)
  have fin : (B6407BetaMarked.finiteOnes f).card=(nativeFiniteOneSites d.D).card := by
    have b : B6407BetaMarked.finiteOnes f = (Finset.univ.filter (fun i => f.k i=1 ∧ B6407LabelFibre.exceptional f i)) := by
      simp only [B6407BetaMarked.finiteOnes, ite_true]
    exact congrArg Finset.card (b.trans (native_representative_marker_sites d).1.symm)
  have exc := B6407H16Total.exceptional_eq_native d
  have regEq : (regular f).card+B6407H16Total.nativeExceptional d.D=d.D.n2 := by
    let r := (regular f).card
    have c : r≤d.D.n2 := (regular2_le f).trans (le_of_eq a₂.symm)
    have ex : d.D.n2-r=B6407H16Total.nativeExceptional d.D :=
      (congrArg (fun n : ℕ => n-r) a₂).trans exc
    exact (congrArg (fun n : ℕ => r+n) ex.symm).trans (Nat.add_sub_of_le c)
  have finLe : (nativeFiniteOneSites d.D).card≤d.D.n1 := by
    unfold nativeFiniteOneSites B6407Table4Common.KerD45Data.n1
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
  have all := d.D.n_sum_eq_N
  change d.D.n0+d.D.n1+d.D.n2+d.D.n3=2097152 at all
  have eq0 : (classCount f 0:ℤ)=(d.D.n0:ℤ) := congrArg Int.ofNat (c₀.trans a₀.symm)
  have rc : (classCount f 1:ℤ)=((d.D.n1-(nativeFiniteOneSites d.D).card:ℕ):ℤ) := by
    exact congrArg Int.ofNat (cOne.trans (congrArg₂ Nat.sub a₁.symm fin))
  have eq1 := rc.trans (Nat.cast_sub (R:=ℤ) finLe)
  have eq2 : (classCount f 2:ℤ)=(nativeFiniteOneSites d.D).card := congrArg Int.ofNat (c₂.trans fin)
  have eq3 : (classCount f 3:ℤ)=2097152-(d.D.n0:ℤ)-d.D.n1-d.D.n3-B6407H16Total.nativeExceptional d.D :=
    (congrArg Int.ofNat c₃).trans (regular_two_cast _ _ _ _ _ _ regEq all)
  have eq4 : (classCount f 4:ℤ)=B6407H16Total.nativeExceptional d.D := congrArg Int.ofNat (c₄.trans exc)
  have eq5 : (classCount f 5:ℤ)=(d.D.n3:ℤ) := congrArg Int.ofNat (c₅.trans a₃.symm)
  exact profile_count_ext (classCount f) (nativeProfile d tau) eq0 eq1 eq2 eq3 eq4 eq5

private theorem cast_cap (b m boost n : ℕ)
    (nz : 1≤2*(b*1482028+m+boost*n)) :
    ((2*(b*1482028+m+boost*n)-1:ℕ):ℤ)=
      2*((b:ℤ)*1482028+m+(boost:ℤ)*n)-1 := by
  rw [Nat.cast_sub nz]
  push_cast
  rfl

private theorem cast_sum_six (a b : Fin 6→ℕ) :
    ((∑ c,a c*b c:ℕ):ℤ)=∑ c,(a c:ℤ)*b c := by
  simp only [Nat.cast_sum,Nat.cast_mul]

private theorem sum_pointwise {J : Type} [Fintype J] (a b : J→ℕ)
    (h : ∀ i,a i=b i) : (∑ i,a i)=∑ i,b i :=
  Finset.sum_congr rfl (fun i _ => h i)

private theorem reclassify_missed {u₀ u₁ : I→K} {q : ℕ} (p : Plan) (f : Model u₀ u₁ q)
    (cap : ∀ i,f.k i≤3) :
    (∑ i,missed p f i)=∑ i,classMiss p (pointClass f i) :=
  sum_pointwise (missed p f) (fun i => classMiss p (pointClass f i))
    (fun i => (classify_site p f i (cap i)).2.1.symm)

private theorem sum_fibers_nat {J : Type} [Fintype J] (classes : J→Fin 6)
    (g : Fin 6→ℕ) :
    (∑ i,g (classes i))=∑ c,(Finset.univ.filter fun i => classes i=c).card*g c := by
  classical
  have h := (Finset.sum_fiberwise_eq_sum_filter' Finset.univ Finset.univ classes g).symm
  simp only [Finset.mem_univ,Finset.filter_true] at h
  exact h.trans (Finset.sum_congr rfl (fun _ _ => Finset.sum_const_nat (fun _ _ => rfl)))

private theorem sum_class_nat {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (g : Fin 6→ℕ) :
    (∑ i,g (pointClass f i))=∑ c,classCount f c*g c := by
  unfold classCount
  exact sum_fibers_nat (pointClass f) g

private theorem class_missed {u₀ u₁ : I→K} {q : ℕ} (p : Plan) (f : Model u₀ u₁ q)
    (cap : ∀ i,f.k i≤3) :
    (∑ i,missed p f i)=∑ c,classCount f c*classMiss p c :=
  (reclassify_missed p f cap).trans (sum_class_nat f (classMiss p))

private theorem spatialCap_cast_positive (b m boost n : ℕ) (hb : 1≤b*1482028) :
    ((2*(b*1482028+m+boost*n)-1:ℕ):ℤ)=2*((b:ℤ)*1482028+m+(boost:ℤ)*n)-1 := by
  apply cast_cap
  omega

private theorem three_count {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (cap : ∀ i,f.k i≤3) : (three f).card=classCount f 5 := by
  have same : three f=Finset.univ.filter (fun i => f.k i=3) := by
    unfold three
    ext i
    simp only [Finset.mem_filter]
  exact (congrArg Finset.card same).trans (class_counts f cap).2.2.2.2.2.symm

private theorem width_native (tag : Bool) {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (cap : ∀ i,f.k i≤3) :
    (spatialCap (selectedPlan tag) f:ℤ)=planWidth tag (fun c => classCount f c) := by
  let p := selectedPlan tag
  let m := ∑ i,missed p f i
  let n := (three f).card
  have base : 1≤p.base*1482028 := by cases tag <;> decide
  have castMiss : (m:ℤ)=∑ c,(classCount f c:ℤ)*classMiss p c :=
    (congrArg Int.ofNat (class_missed p f cap)).trans (cast_sum_six (classCount f) (classMiss p))
  have th' : (n:ℤ)=(classCount f 5:ℤ) := congrArg Int.ofNat (three_count f cap)
  let form (v cnt : ℤ) := 2*((p.base:ℤ)*1482028+v+((p.b:ℤ)+p.boost)*cnt)-1
  calc
    (spatialCap p f:ℤ)=form m n := by
      have h := spatialCap_cast_positive p.base m (p.b+p.boost) n base
      exact h.trans (congrArg (fun l : ℤ => 2*((p.base:ℤ)*1482028+m+l*n)-1)
        (Nat.cast_add p.b p.boost))
    _ = planWidth tag (fun c => classCount f c) := congrArg₂ form castMiss th'

private theorem nat_rooms (tag : Bool) (W WF tau : ℕ)
    (sr : 1048575*((selectedPlan tag).J+(selectedPlan tag).s:ℤ)+tau*(selectedPlan tag).s≤W)
    (cr : 1048575*((selectedPlan tag).J+(selectedPlan tag).s-5:ℤ)+tau*((selectedPlan tag).s-1:ℤ)≤(W:ℤ)-WF) :
    WF≤W ∧ 1048575*((selectedPlan tag).J+(selectedPlan tag).s)+tau*(selectedPlan tag).s≤W ∧
      1048575*((selectedPlan tag).J-4+((selectedPlan tag).s-1))+tau*((selectedPlan tag).s-1)≤W-WF := by
  cases tag <;> norm_num [selectedPlan,plan13,plan16] at sr cr ⊢ <;> omega

private theorem seed_rooms (tag : Bool) (q H h : ℕ) (hq : q=1 ∨ q=2)
    (hi : H≤40*q) (bound : h+5*q≤H) :
    let p := selectedPlan tag
    H≤q*p.seed ∧ q*(p.J+p.s)+h*p.s≤q*p.seed+1 ∧
      q*(p.J-4+(p.s-1))+h*(p.s-1)≤q*p.seed-H+1 := by
  rcases hq with rfl|rfl <;> cases tag <;> norm_num [selectedPlan,plan13,plan16] at * <;> omega

private theorem local_seed_rooms (tag : Bool) (q H m k : ℕ) (hq : q=1 ∨ q=2)
    (hi : H≤40*q) (mv : m≤12000) :
    let p := selectedPlan tag
    q*(p.s+2*m)≤q*p.seed+1 ∧ q*(p.s-1+2*(m-k))≤q*p.seed-H+1 := by
  have mm := Nat.sub_le m k
  rcases hq with rfl|rfl <;> cases tag <;> norm_num [selectedPlan,plan13,plan16] at * <;> omega

private theorem primary_bound (tag : Bool) {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) :
    primary (selectedPlan tag) f i≤12000 := by
  cases tag <;> unfold primary missed <;> split_ifs <;> decide

private theorem rectangle_direct (w W s q T J tau h : ℕ) (a : ℤ) (hw : 1≤w) (hs : 0<s) :
    rectangleDimension w W s q T J tau h a =
      momentFormula (affineMoments w s J (J+s+1)) W T q h tau a :=
  rectangle_moment_formula w W s q T J tau h a hw hs

private theorem source_eq (tag : Bool) (q h W tau : ℕ) :
    let p := selectedPlan tag
    rectangleDimension 1048575 W p.s q (q*p.seed) p.J tau h 1=
      momentFormula (sourceMoments tag) W ((q:ℤ)*p.seed) q h tau 1 := by
  cases tag
  · change rectangleDimension 1048575 W 4400 q (q*1500000000) 24564 tau h 1 =
      momentFormula (sourceMoments false) W ((q:ℤ)*1500000000) q h tau 1
    have ht : ((q*1500000000:ℕ):ℤ)=(q:ℤ)*1500000000 := by push_cast <;> rfl
    rw [←ht]
    exact (rectangle_direct 1048575 W 4400 q (q*1500000000) 24564 tau h 1 (by decide) (by decide)).trans
      (congrArg (fun a => momentFormula a W (q*1500000000:ℕ) q h tau 1) source_13)
  · change rectangleDimension 1048575 W 3080 q (q*850000000) 17195 tau h 1 =
      momentFormula (sourceMoments true) W ((q:ℤ)*850000000) q h tau 1
    have ht : ((q*850000000:ℕ):ℤ)=(q:ℤ)*850000000 := by push_cast <;> rfl
    rw [←ht]
    exact (rectangle_direct 1048575 W 3080 q (q*850000000) 17195 tau h 1 (by decide) (by decide)).trans
      (congrArg (fun a => momentFormula a W (q*850000000:ℕ) q h tau 1) source_16)

private theorem cofactor_eq (tag : Bool) (q H h W WF tau : ℕ)
    (hWF : WF≤W) (hH : H≤q*(selectedPlan tag).seed) :
    let p := selectedPlan tag
    rectangleDimension 1048575 (W-WF) (p.s-1) q (q*p.seed-H) (p.J-4) tau h 2=
      momentFormula (cofactorMoments tag) ((W:ℤ)-WF) ((q:ℤ)*p.seed-H) q h tau 2 := by
  cases tag
  · change H≤q*1500000000 at hH
    change rectangleDimension 1048575 (W-WF) 4399 q (q*1500000000-H) 24560 tau h 2 =
      momentFormula (cofactorMoments false) ((W:ℤ)-WF) ((q:ℤ)*1500000000-H) q h tau 2
    have ht : (((q*1500000000-H:ℕ):ℤ))=(q:ℤ)*1500000000-H := by rw [Nat.cast_sub hH]; push_cast <;> rfl
    rw [←Nat.cast_sub hWF,←ht]
    exact (rectangle_direct 1048575 (W-WF) 4399 q (q*1500000000-H) 24560 tau h 2 (by decide) (by decide)).trans
      (congrArg (fun a => momentFormula a (W-WF:ℕ) (q*1500000000-H:ℕ) q h tau 2) cofactor_13)
  · change H≤q*850000000 at hH
    change rectangleDimension 1048575 (W-WF) 3079 q (q*850000000-H) 17191 tau h 2 =
      momentFormula (cofactorMoments true) ((W:ℤ)-WF) ((q:ℤ)*850000000-H) q h tau 2
    have ht : (((q*850000000-H:ℕ):ℤ))=(q:ℤ)*850000000-H := by rw [Nat.cast_sub hH]; push_cast <;> rfl
    rw [←Nat.cast_sub hWF,←ht]
    exact (rectangle_direct 1048575 (W-WF) 3079 q (q*850000000-H) 17191 tau h 2 (by decide) (by decide)).trans
      (congrArg (fun a => momentFormula a (W-WF:ℕ) (q*850000000-H:ℕ) q h tau 2) cofactor_16)

private theorem fit_from_bounds
    (aRows aCols rRows eRows eCols extRows cof src : ℕ) (rs rc debt : ℤ)
    (hs : rs ≤ 2*(src:ℤ)) (hc : 2*(cof:ℤ) ≤ rc)
    (hd : (aRows:ℤ)-aCols+rRows+eRows-eCols ≤ debt)
    (pos : 0 < rs-rc-2*debt-2*(extRows:ℤ)) :
    aRows+rRows+eRows+extRows+cof < src+aCols+eCols := by omega

theorem surplus_of_exterior_lower6411 {u₀ u₁ : I→K} {q : ℕ} (tag : Bool) (hq : q=1 ∨ q=2) (f : Model u₀ u₁ q)
    (window : ResidualWindow f) {z : K} {P : K[X]} {Az : Finset I}
    (native : NativeAt f z P Az) (cap : ∀ i,f.k i≤3)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (rho : K[X]) (pass : ExteriorLowerPass6411 tag (nativeProfile native d.natDegree) rho.natDegree) :
    NativeExteriorSurplus6411 (selectedPlan tag) f d rho := by
  classical
  let p := selectedPlan tag
  let H := mixed q f.F
  let h := seedDegree d
  let tau := d.natDegree
  let r := rho.natDegree
  let W := spatialCap p f+512*r
  let T := q*p.seed
  let a := nativeProfile native tau
  have wEq : (W:ℤ)=planWidth tag a.counts+512*(r:ℤ) := by
    dsimp only [W]
    push_cast
    rw [←counts_native native cap tau]
    rw [width_native tag f cap]
  have aW : a.wf=(f.WF:ℤ) := by simp only [a,nativeProfile,native.weight]
  have w0 : 5242874≤a.wf := by rw [aW]; exact_mod_cast window.lower
  have enc := exterior_encoded6411 tag a r (Int.natCast_nonneg _) w0 (by dsimp [a,nativeProfile]; positivity)
    (by dsimp [a,nativeProfile]; positivity) (by dsimp [a,nativeProfile]; positivity)
    (by dsimp [a,nativeProfile]; positivity) (by dsimp [a,nativeProfile]; positivity)
    (by dsimp [a,nativeProfile]; positivity) pass
  have aT : a.tau=(tau:ℤ) := rfl
  obtain ⟨wle,sr,cr⟩ := nat_rooms tag W f.WF tau (by simpa only [←wEq,aT] using enc.1)
    (by simpa only [←wEq,aW,aT] using enc.2.1)
  have hshape := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
  obtain ⟨hT,ss,cs⟩ := seed_rooms tag q H h hq window.height.le hshape
  have pos := exterior_positive6411 tag q H h hq window.height.le hshape a r (enc.2.2 q hq)
  have src := (rectangle_bounds 1048575 W p.s q T p.J tau h (by decide) sr ss).1
  have cof := (rectangle_bounds 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h (by decide) cr cs).2
  rw [source_eq tag q h W tau] at src
  rw [cofactor_eq tag q H h W f.WF tau wle hT] at cof
  have debt := native_debt_le p f cap H hT (by cases tag <;> decide)
    (fun i => (local_seed_rooms tag q H (primary p f i) (f.k i) hq window.height.le (primary_bound tag f i)).1)
    (fun i => (local_seed_rooms tag q H (primary p f i) (f.k i) hq window.height.le (primary_bound tag f i)).2)
  have de : classDebt p q H (classCount f) ≤ debtFormula tag q H a.counts := by
    have ec : (fun c => (classCount f c:ℤ)) = a.counts := counts_native native cap tau
    exact le_of_eq ((debt_formula_eq tag q H (classCount f)).trans (congrArg (debtFormula tag q H) ec))
  have debt' := le_trans debt de
  let fm (WW : ℤ) (WWF : ℤ) (tt : ℤ) :=
    momentFormula (sourceMoments tag) WW ((q:ℤ)*p.seed) q h tt 1 -
      momentFormula (cofactorMoments tag) (WW-WWF) ((q:ℤ)*p.seed-H) q h tt 2 -
      2*debtFormula tag q H a.counts
  let extRows := Fintype.card (ExteriorTests 256 p.J p.s (T+p.s*H) r)
  have eRows : (extRows:ℤ)=(exteriorUnits6411 tag:ℤ)*((q:ℤ)*p.seed+(p.s:ℤ)*H+1)*r := by
    dsimp only [extRows,T,p]
    rw [exteriorTests_card6411,exteriorUnits_eq6411]
    push_cast
    rfl
  have wf : fm (W:ℤ) f.WF tau - 2*(extRows:ℤ) = exteriorRaw6411 tag q H h a r := by
    unfold exteriorRaw6411 rawMargin exteriorDelta6411 exteriorSlope6411 fm momentFormula
    rw [wEq,←aW,←aT,eRows]
    ring
  have positive : 0 < fm (W:ℤ) f.WF tau - 2*(extRows:ℤ) := wf.symm ▸ pos
  let R := ↥(regularSites f)
  let E := ↥(exceptionalSites f)
  have comb := fit_from_bounds
    (∑ i,Fintype.card (Seeds (primary p f i) p.s q T))
    (∑ i,Fintype.card (Seeds (primary p f i-f.k i) (p.s-1) q (T-H)))
    (∑ i : R,Fintype.card (B6402RegularSystem.Tests (primaryTest p f i.val) p.s
      (missed p f i.val) p.J (T+p.s*H)))
    (Fintype.card (ExceptionalRows E p.s (p.J+p.s) T H (fun e => missed p f e.val)))
    (Fintype.card (ExceptionalColumns E p.s (p.J+p.s) T H (fun e => missed p f e.val) (fun e => tailDegree f e.val)))
    extRows
    (gradedCount 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h)
    (gradedCount 1048575 W p.s q T p.J tau h)
    (momentFormula (sourceMoments tag) W ((q:ℤ)*p.seed) q h tau 1)
    (momentFormula (cofactorMoments tag) ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2)
    (debtFormula tag q H a.counts) src cof debt' positive
  unfold NativeExteriorSurplus6411
  change
    (∑ i,Fintype.card (Seeds (primary p f i) p.s q T))+
    (∑ i : R,Fintype.card (B6402RegularSystem.Tests (primaryTest p f i.val) p.s
      (missed p f i.val) p.J (T+p.s*H)))+
    Fintype.card (ExceptionalRows E p.s (p.J+p.s) T H (fun e => missed p f e.val))+
    extRows+
    Fintype.card (GradedSlots wY (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h) <
    Fintype.card (GradedSlots wY W p.s q T p.J tau h)+
    (∑ i,Fintype.card (Seeds (primary p f i-f.k i) (p.s-1) q (T-H)))+
    Fintype.card (ExceptionalColumns E p.s (p.J+p.s) T H (fun e => missed p f e.val) (fun e => tailDegree f e.val))
  rw [gradedCount_card wY W p.s q T p.J tau h (by decide),
    gradedCount_card wY (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h (by decide)]
  exact comb

#print axioms surplus_of_exterior_lower6411
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
