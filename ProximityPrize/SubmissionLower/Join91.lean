import ProximityPrize.SubmissionLower.MiddleDispatch6990
import ProximityPrize.SubmissionLower.Pieces6990
import ProximityPrize.SubmissionLower.AxisTail6990
import ProximityPrize.SubmissionLower.Table80

/- The terminal chart is assembled from the leaf and surface estimates of
   the private q280 development, using gunjoh001 8991a39f and e02d44a6
   (Apache-2.0). The same projected parents must supply the short and
   long seed estimates. Keep the control and projection from combine. -/
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.MiddleGross6990
noncomputable section
open Research6966 Research6969 Leaf6990
open K1_14 K1_14_3 Polynomial Finset
open K1_14_1 (PoleData CRTLift)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Lower6960.Far6978RescueGeometry (Model Family word)
open MiddlePacket6990 Koala6978.ShaveS2Core
open WideData (terminalShape)
open PadeNativeQuotient (axis)
open scoped Classical

variable {u : P1.Words} {del : Finset K1.I} {M : Model u del} {Γ : Finset K1.K}
  {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
  {P : Packet F Crt} {G : Pade.Row SeedField} {N : PadeNativeQuotient.Native G}
  {H J : Equation} {S : Off6990.Parts F (Γ \ P.paid) P.parents N.poly P.projected H J}

private structure Route91 (P : Packet F Crt) {G : Pade.Row SeedField}
    (N : PadeNativeQuotient.Native G) {H J : Equation}
    (S : Off6990.Parts F (Γ \ P.paid) P.parents N.poly P.projected H J) : Prop where
  lo : 2390 ≤ M.overhead.toNat
  hi : M.overhead.toNat ≤ 2619
  gp : G.primitive
  proj : ProjectedProduct P.parents P.projected
  live : P.parents.Nonempty
  ctl : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents)
    (content P.projected.natDegree G.graphDegree)
  seen : NativeWitnessBank.witnessed N (NearBook.owning N.poly P.parents) H
  lim : J.natDegree ≤ content P.projected.natDegree G.graphDegree - G.graphDegree

private def largeSeed (e o a t x : ℕ) : Leaf6990.Case :=
  ⟨Leaf6990.bank,e,a,e-o,0,2*t+1,491000-x,x⟩

private theorem limit91 (r : Route91 P N S) (phys : HelperPhysicalModel.Model Crt N.poly)
    {a e o t x : ℕ} (ga : G.graphDegree = a)
    (deg : e ≤ P.projected.natDegree)
    (small : content P.projected.natDegree G.graphDegree ≤ o+a)
    (gap : o+a ≤ e) (many : 2*a-1 < e-o) (side : x ≤ 491000)
    (cert : Positive (largeSeed e o a t x) 2390 2619) :
    ∀ z, axis N.poly z ≤ t := by
  have pos : 1 ≤ G.graphDegree := (Nat.succ_le_succ (Nat.zero_le _)).trans (le_max_left ..)
  have bad : ¬ Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep))
      (Pade.Native.sheets P.parents) (a-1) := by
    intro yes
    have b := yes ∅ (fun _ => 0) (by simp)
    rw [Pade.Row.degree_map] at b
    omega
  obtain ⟨n,low,high,take⟩ := Mix86.select6990 P.parents r.live P.geo r.proj deg
    (small.trans gap) G r.gp ga r.ctl bad
  obtain ⟨i,j,ni,ix,jy,good⟩ := cert n (by change e-o ≤ n; omega) (by change n ≤ e; omega)
  obtain ⟨s,v,w,sn,vn,dis,hit,away⟩ := take i j ix jy
  intro z
  by_contra! big
  have above : (largeSeed e o a t x).stepSeed ≤ axis N.poly 0 ∨
      (largeSeed e o a t x).stepSeed ≤ axis N.poly 1 := by
    change (2*t+1+1)/2 ≤ axis N.poly 0 ∨ (2*t+1+1)/2 ≤ axis N.poly 1
    fin_cases z
    · left
      change t < axis N.poly 0 at big
      omega
    · right
      change t < axis N.poly 1 at big
      omega
  have hlo := r.lo
  exact excluded_axis (largeSeed e o a t x) (by omega) r.lo r.hi (by decide)
    (by change 900 < 131071 - 2619; decide)
    (by change 4010 * (131071 - 2390) ≤ 2888 * 179526; decide)
    (by change 2888 * 179526 < K1.p; decide) (by change 0 < 2888 * 179526; decide)
    Leaf6990.rank (by change 491000-x+x ≤ 491000; omega) (show 0 < e by omega) good
    Crt (word M) (env := terminalShape)
    (by unfold TerminalBanks.inside; simp only [largeSeed, Leaf6990.bank, Case.shape]; decide)
    P.geo P.terminal r.proj deg r.gp ga N phys (Nat.zero_le _) above
    s v w sn vn dis (many.trans_le ni) hit away

private def entryPrice (a s : ℕ) : ℕ :=
  if a=1 then NativeAffineShave.tightAffineFee 179526 133690 s
  else Mid80.NewSmall.smallCap a s

private theorem start91 (r : Route91 P N S) {a s : ℕ} (ga : G.graphDegree = a)
    (sizes : 1 ≤ a ∧ a ≤ 7 ∧ 1 ≤ s ∧ s < K1.p ∧ (a ≠ 1 → s ≤ 55))
    (early : seedDegree N.poly ≤ s) :
    S.onLabels.card ≤ entryPrice a s := by
  have sub : S.onLabels ⊆ Γ := S.onSub.trans sdiff_subset
  have roots : ∀ z ∈ S.onLabels, jetAt N.poly (M.label z) (F.scalar z) = 0 := by
    intro z hz
    obtain ⟨q,hq,atQ⟩ := S.onSurface z hz
    exact atQ _ (mem_filter.mp hq).2
  have prime := Research6969.OrdinaryCell.native_prime N r.gp
  have slope := NativeGraphMarks.slope_degree N r.gp
  have grade := (HelperWeightCap.native_degree N r.gp).trans ga
  rcases sizes with ⟨pa,ma,ps,ms,sz⟩
  unfold entryPrice
  split
  next one =>
    have price := MiddleDispatch6990.plane_fee (F := F) N.poly prime slope (grade.trans one) r.hi s ms early
    exact (card_le_card (fun z hz => mem_filter.mpr ⟨sub hz,roots z hz⟩)).trans price
  next more =>
    obtain ⟨D',⟨Crt'⟩,safe,res⟩ := Lower6960.Far6978PoleChart.of_family M F
    exact Mid80.NewSmall.seed_zero_card_le F sub Crt' r.lo r.hi safe res (by omega : 2 ≤ a)
      ma ps (sz more) prime slope grade early roots

private def gradeTest (e b a o : ℕ) : Prop :=
  (e ≤ 51 → b ≤ 51 ∧ b-35 ≤ o) ∧
  (e ≤ 52 → 52 ≤ b → content52 a ≤ o+a) ∧ (53 ≤ b → content53 a ≤ o+a)
private instance (e b a o : ℕ) : Decidable (gradeTest e b a o) := by
  unfold gradeTest
  infer_instance

private theorem band91 (r : Route91 P N S) {a : ℕ} (ga : G.graphDegree = a)
    (e b o s t x : ℕ) (first : e ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ b)
    (ok : gradeTest e b a o ∧ o+a ≤ e ∧ 2*a-1 < e-o ∧ x ≤ 491000 ∧
      1 ≤ a ∧ a ≤ 7 ∧ 1 ≤ s ∧ s < K1.p ∧ (a ≠ 1 → s ≤ 55))
    (short : every (fun i => fitsPay (entryPrice a s) i) o = true)
    (tail : Positive (largeSeed e o a t x) 2390 2619)
    (between : ∀ (ctx : Half6990.Context Crt (word M) N (NearBook.owning N.poly P.parents) H terminalShape)
      (phys : HelperPhysicalModel.Model Crt N.poly),
      J.natDegree ≤ o → s+1 ≤ seedDegree N.poly → (∀ z, axis N.poly z ≤ t) →
      S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  rcases ok with ⟨⟨left,at52,right⟩,gap,many,side,sizes⟩
  have small : content P.projected.natDegree G.graphDegree ≤ o+a := by
    rw [ga]
    unfold content
    split
    next sm =>
      have h := left (first.trans sm)
      omega
    next large =>
      split
      next exact52 => exact at52 (by omega) (by omega)
      next other => exact right (by omega)
  have off : J.natDegree ≤ o := by
    have le := r.lim
    omega
  by_cases early : seedDegree N.poly ≤ s
  · have price := start91 r ga sizes early
    have cap : entryPrice a s + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 :=
      of_decide_eq_true (every_spec short off)
    omega
  obtain ⟨phys⟩ := HelperPhysicalModel.exists_model Crt (NativeWitnessBank.irreducible N r.gp)
    (by rw [NativeGraphMarks.slope_degree N r.gp]; decide)
  have upper := limit91 r phys ga first small gap many side tail
  refine between ⟨r.lo,r.hi,r.gp,r.seen,NearTerminal.seeded_of_positive (by omega),?_,?_,?_⟩
    phys off (by omega) upper
  · unfold TerminalBanks.inside
    simp only [Leaf6990.bank]
    decide
  · exact fun q h => P.geo q (mem_filter.mp h).1
  · exact fun q h => P.terminal q (mem_filter.mp h).1

private theorem band_1_39 (r : Route91 P N S) (ga : G.graphDegree = 1)
    (first : 39 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 44) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 39 44 9 120 60 15779 first last (by decide +kernel)
    (by decide +kernel) (positive [30, 33, 39] (by decide +kernel)) ?_
  intro ctx phys off low upper
  have sum := Gate6990.seedDegree_le_axis_sum N.poly
  have h₀ := upper 0
  have h₁ := upper 1
  omega

private theorem band_1_45 (r : Route91 P N S) (ga : G.graphDegree = 1)
    (first : 45 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 48) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 45 48 13 102 51 16275 first last (by decide +kernel)
    (by decide +kernel) (positive [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45] (by decide +kernel)) ?_
  intro ctx phys off low upper
  have sum := Gate6990.seedDegree_le_axis_sum N.poly
  have h₀ := upper 0
  have h₁ := upper 1
  omega

private theorem band_1_49 (r : Route91 P N S) (ga : G.graphDegree = 1)
    (first : 49 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 51) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 49 51 16 94 47 18000 first last (by decide +kernel)
    (by decide +kernel) (positive [33, 35, 37, 39, 42, 45, 48, 49] (by decide +kernel)) ?_
  intro ctx phys off low upper
  have sum := Gate6990.seedDegree_le_axis_sum N.poly
  have h₀ := upper 0
  have h₁ := upper 1
  omega

private theorem band_1_52 (r : Route91 P N S) (ga : G.graphDegree = 1)
    (first : 52 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 52) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 52 52 24 104 52 23200 first last (by decide +kernel)
    (by decide +kernel) (positive [28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52] (by decide +kernel)) ?_
  intro ctx phys off low upper
  have sum := Gate6990.seedDegree_le_axis_sum N.poly
  have h₀ := upper 0
  have h₁ := upper 1
  omega

private theorem band_1_53 (r : Route91 P N S) (ga : G.graphDegree = 1)
    (first : 53 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 3000) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 53 3000 25 114 57 25487 first last (by decide +kernel)
    (by decide +kernel) (positive [28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53] (by decide +kernel)) ?_
  intro ctx phys off low upper
  have sum := Gate6990.seedDegree_le_axis_sum N.poly
  have h₀ := upper 0
  have h₁ := upper 1
  omega

private theorem band_2_39 (r : Route91 P N S) (ga : G.graphDegree = 2)
    (first : 39 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 44) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 39 44 9 55 71 19311 first last (by decide +kernel)
    (by decide +kernel) (positive [30, 32, 38, 39] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_2_39 (P := P) N S ctx phys ga last off low upper

private theorem band_2_45 (r : Route91 P N S) (ga : G.graphDegree = 2)
    (first : 45 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 48) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 45 48 13 55 57 21146 first last (by decide +kernel)
    (by decide +kernel) (positive [32, 33, 35, 37, 40, 43, 45] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_2_45 (P := P) N S ctx phys ga last off low upper

private theorem band_2_49 (r : Route91 P N S) (ga : G.graphDegree = 2)
    (first : 49 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 51) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 49 51 16 55 53 22217 first last (by decide +kernel)
    (by decide +kernel) (positive [33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_2_49 (P := P) N S ctx phys ga last off low upper

private theorem band_2_52 (r : Route91 P N S) (ga : G.graphDegree = 2)
    (first : 52 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 52) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 52 52 19 55 50 21230 first last (by decide +kernel)
    (by decide +kernel) (positive [33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_2_52 (P := P) N S ctx phys ga last off low upper

private theorem band_2_53 (r : Route91 P N S) (ga : G.graphDegree = 2)
    (first : 53 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 63) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 53 63 17 55 49 19806 first last (by decide +kernel)
    (by decide +kernel) (positive [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_2_53 (P := P) N S ctx phys ga last off low upper

private theorem band_2_64 (r : Route91 P N S) (ga : G.graphDegree = 2)
    (first : 64 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 84) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 64 84 17 55 44 16759 first last (by decide +kernel)
    (by decide +kernel) (positive [60, 64] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_2_64 (P := P) N S ctx phys ga last off low upper

private theorem band_2_85 (r : Route91 P N S) (ga : G.graphDegree = 2)
    (first : 85 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 109) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 85 109 17 55 31 10663 first last (by decide +kernel)
    (by decide +kernel) (positive [74, 79, 82, 84, 85] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_2_85 (P := P) N S ctx phys ga last off low upper

private theorem band_2_110 (r : Route91 P N S) (ga : G.graphDegree = 2)
    (first : 110 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 134) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 110 134 17 55 28 10410 first last (by decide +kernel)
    (by decide +kernel) (positive [93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_2_110 (P := P) N S ctx phys ga last off low upper

private theorem band_2_135 (r : Route91 P N S) (ga : G.graphDegree = 2)
    (first : 135 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 3000) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 135 3000 17 52 26 9962 first last (by decide +kernel)
    (by decide +kernel) (positive [118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] (by decide +kernel)) ?_
  intro ctx phys off low upper
  have sum := Gate6990.seedDegree_le_axis_sum N.poly
  have h₀ := upper 0
  have h₁ := upper 1
  omega

private theorem band_3_39 (r : Route91 P N S) (ga : G.graphDegree = 3)
    (first : 39 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 44) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 39 44 9 55 85 24443 first last (by decide +kernel)
    (by decide +kernel) (positive [30, 32, 36, 39] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_3_39 (P := P) N S ctx phys ga last off low upper

private theorem band_3_45 (r : Route91 P N S) (ga : G.graphDegree = 3)
    (first : 45 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 48) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 45 48 13 55 62 26256 first last (by decide +kernel)
    (by decide +kernel) (positive [32, 33, 35, 37, 39, 41, 42, 43, 44, 45] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_3_45 (P := P) N S ctx phys ga last off low upper

private theorem band_3_49 (r : Route91 P N S) (ga : G.graphDegree = 3)
    (first : 49 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 51) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 49 51 16 55 55 24004 first last (by decide +kernel)
    (by decide +kernel) (positive [33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_3_49 (P := P) N S ctx phys ga last off low upper

private theorem band_3_52 (r : Route91 P N S) (ga : G.graphDegree = 3)
    (first : 52 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 52) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 52 52 11 55 52 20144 first last (by decide +kernel)
    (by decide +kernel) (positive [46, 52] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_3_52 (P := P) N S ctx phys ga last off low upper

private theorem band_3_53 (r : Route91 P N S) (ga : G.graphDegree = 3)
    (first : 53 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 63) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 53 63 11 55 51 19475 first last (by decide +kernel)
    (by decide +kernel) (positive [42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_3_53 (P := P) N S ctx phys ga last off low upper

private theorem band_3_64 (r : Route91 P N S) (ga : G.graphDegree = 3)
    (first : 64 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 71) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 64 71 11 55 37 12579 first last (by decide +kernel)
    (by decide +kernel) (positive [53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_3_64 (P := P) N S ctx phys ga last off low upper

private theorem band_3_72 (r : Route91 P N S) (ga : G.graphDegree = 3)
    (first : 72 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 84) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 72 84 11 55 34 12035 first last (by decide +kernel)
    (by decide +kernel) (positive [63, 66, 68, 69, 70, 71, 72] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_3_72 (P := P) N S ctx phys ga last off low upper

private theorem band_3_85 (r : Route91 P N S) (ga : G.graphDegree = 3)
    (first : 85 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 100) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 85 100 11 55 31 11500 first last (by decide +kernel)
    (by decide +kernel) (positive [79, 82, 84, 85] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_3_85 (P := P) N S ctx phys ga last off low upper

private theorem band_3_101 (r : Route91 P N S) (ga : G.graphDegree = 3)
    (first : 101 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 129) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 101 129 11 55 28 11106 first last (by decide +kernel)
    (by decide +kernel) (positive [90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_3_101 (P := P) N S ctx phys ga last off low upper

private theorem band_3_130 (r : Route91 P N S) (ga : G.graphDegree = 3)
    (first : 130 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 3000) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 130 3000 11 52 26 10880 first last (by decide +kernel)
    (by decide +kernel) (positive [129, 130] (by decide +kernel)) ?_
  intro ctx phys off low upper
  have sum := Gate6990.seedDegree_le_axis_sum N.poly
  have h₀ := upper 0
  have h₁ := upper 1
  omega

private theorem band_4_39 (r : Route91 P N S) (ga : G.graphDegree = 4)
    (first : 39 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 44) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 39 44 9 55 101 33065 first last (by decide +kernel)
    (by decide +kernel) (positive [30, 31, 33, 36, 39] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_4_39 (P := P) N S ctx phys ga last off low upper

private theorem band_4_45 (r : Route91 P N S) (ga : G.graphDegree = 4)
    (first : 45 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 48) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 45 48 13 55 68 30887 first last (by decide +kernel)
    (by decide +kernel) (positive [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_4_45 (P := P) N S ctx phys ga last off low upper

private theorem band_4_49 (r : Route91 P N S) (ga : G.graphDegree = 4)
    (first : 49 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 51) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 49 51 16 53 71 32640 first last (by decide +kernel)
    (by decide +kernel) (positive [33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_4_49 (P := P) N S ctx phys ga last off low upper

private theorem band_4_52 (r : Route91 P N S) (ga : G.graphDegree = 4)
    (first : 52 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 52) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 52 52 7 55 52 24944 first last (by decide +kernel)
    (by decide +kernel) (positive [48, 50, 51, 52] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_4_52 (P := P) N S ctx phys ga last off low upper

private theorem band_4_53 (r : Route91 P N S) (ga : G.graphDegree = 4)
    (first : 53 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 63) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 53 63 7 55 51 19089 first last (by decide +kernel)
    (by decide +kernel) (positive [46, 47, 48, 49, 50, 51, 52, 53] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_4_53 (P := P) N S ctx phys ga last off low upper

private theorem band_4_64 (r : Route91 P N S) (ga : G.graphDegree = 4)
    (first : 64 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 71) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 64 71 7 55 37 13983 first last (by decide +kernel)
    (by decide +kernel) (positive [57, 58, 59, 60, 61, 62, 63, 64] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_4_64 (P := P) N S ctx phys ga last off low upper

private theorem band_4_72 (r : Route91 P N S) (ga : G.graphDegree = 4)
    (first : 72 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 84) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 72 84 7 55 34 13544 first last (by decide +kernel)
    (by decide +kernel) (positive [65, 66, 67, 68, 69, 70, 71, 72] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_4_72 (P := P) N S ctx phys ga last off low upper

private theorem band_4_85 (r : Route91 P N S) (ga : G.graphDegree = 4)
    (first : 85 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 100) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 85 100 7 55 30 12833 first last (by decide +kernel)
    (by decide +kernel) (positive [82, 84, 85] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_4_85 (P := P) N S ctx phys ga last off low upper

private theorem band_4_101 (r : Route91 P N S) (ga : G.graphDegree = 4)
    (first : 101 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 111) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 101 111 7 55 28 12585 first last (by decide +kernel)
    (by decide +kernel) (positive [100, 101] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_4_101 (P := P) N S ctx phys ga last off low upper

private theorem band_4_112 (r : Route91 P N S) (ga : G.graphDegree = 4)
    (first : 112 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 3000) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 112 3000 7 54 27 12014 first last (by decide +kernel)
    (by decide +kernel) (positive [110, 112] (by decide +kernel)) ?_
  intro ctx phys off low upper
  have sum := Gate6990.seedDegree_le_axis_sum N.poly
  have h₀ := upper 0
  have h₁ := upper 1
  omega

private theorem band_5_39 (r : Route91 P N S) (ga : G.graphDegree = 5)
    (first : 39 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 44) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 39 44 9 50 119 48045 first last (by decide +kernel)
    (by decide +kernel) (positive [30, 31, 32, 34, 36, 38, 39] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_5_39 (P := P) N S ctx phys ga last off low upper

private theorem band_5_45 (r : Route91 P N S) (ga : G.graphDegree = 5)
    (first : 45 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 48) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 45 48 13 48 78 38127 first last (by decide +kernel)
    (by decide +kernel) (positive [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_5_45 (P := P) N S ctx phys ga last off low upper

private theorem band_5_49 (r : Route91 P N S) (ga : G.graphDegree = 5)
    (first : 49 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 51) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 49 51 16 47 59 29731 first last (by decide +kernel)
    (by decide +kernel) (positive [33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_5_49 (P := P) N S ctx phys ga last off low upper

private theorem band_5_52 (r : Route91 P N S) (ga : G.graphDegree = 5)
    (first : 52 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 52) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 52 52 4 51 48 17759 first last (by decide +kernel)
    (by decide +kernel) (positive [48, 49, 50, 51, 52] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_5_52 (P := P) N S ctx phys ga last off low upper

private theorem band_5_53 (r : Route91 P N S) (ga : G.graphDegree = 5)
    (first : 53 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 63) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 53 63 3 51 47 17671 first last (by decide +kernel)
    (by decide +kernel) (positive [50, 51, 52, 53] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_5_53 (P := P) N S ctx phys ga last off low upper

private theorem band_5_64 (r : Route91 P N S) (ga : G.graphDegree = 5)
    (first : 64 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 64) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 64 64 3 51 37 16073 first last (by decide +kernel)
    (by decide +kernel) (positive [61, 62, 63, 64] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_5_64 (P := P) N S ctx phys ga last off low upper

private theorem band_5_65 (r : Route91 P N S) (ga : G.graphDegree = 5)
    (first : 65 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 66) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 65 66 3 51 37 15983 first last (by decide +kernel)
    (by decide +kernel) (positive [63, 64, 65] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_5_65 (P := P) N S ctx phys ga last off low upper

private theorem band_5_67 (r : Route91 P N S) (ga : G.graphDegree = 5)
    (first : 67 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 67) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 67 67 3 51 36 15839 first last (by decide +kernel)
    (by decide +kernel) (positive [65, 66, 67] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_5_67 (P := P) N S ctx phys ga last off low upper

private theorem band_5_68 (r : Route91 P N S) (ga : G.graphDegree = 5)
    (first : 68 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 71) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 68 71 3 51 35 15803 first last (by decide +kernel)
    (by decide +kernel) (positive [65, 66, 67, 68] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_5_68 (P := P) N S ctx phys ga last off low upper

private theorem band_5_72 (r : Route91 P N S) (ga : G.graphDegree = 5)
    (first : 72 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 84) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 72 84 3 51 33 15401 first last (by decide +kernel)
    (by decide +kernel) (positive [69, 70, 71, 72] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_5_72 (P := P) N S ctx phys ga last off low upper

private theorem band_5_85 (r : Route91 P N S) (ga : G.graphDegree = 5)
    (first : 85 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 100) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 85 100 3 51 29 15059 first last (by decide +kernel)
    (by decide +kernel) (positive [84, 85] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_5_85 (P := P) N S ctx phys ga last off low upper

private theorem band_5_101 (r : Route91 P N S) (ga : G.graphDegree = 5)
    (first : 101 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 105) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 101 105 3 51 26 14795 first last (by decide +kernel)
    (by decide +kernel) (positive [100, 101] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_5_101 (P := P) N S ctx phys ga last off low upper

private theorem band_5_106 (r : Route91 P N S) (ga : G.graphDegree = 5)
    (first : 106 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 107) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 106 107 3 51 26 14585 first last (by decide +kernel)
    (by decide +kernel) (positive [105, 106] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_5_106 (P := P) N S ctx phys ga last off low upper

private theorem band_6_39 (r : Route91 P N S) (ga : G.graphDegree = 6)
    (first : 39 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 44) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 39 44 9 45 141 66731 first last (by decide +kernel)
    (by decide +kernel) (positive [30, 31, 33, 35, 37, 38, 39] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_6_39 (P := P) N S ctx phys ga last off low upper

private theorem band_6_45 (r : Route91 P N S) (ga : G.graphDegree = 6)
    (first : 45 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 48) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 45 48 13 43 78 44639 first last (by decide +kernel)
    (by decide +kernel) (positive [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_6_45 (P := P) N S ctx phys ga last off low upper

private theorem band_6_49 (r : Route91 P N S) (ga : G.graphDegree = 6)
    (first : 49 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 51) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 49 51 16 42 58 35022 first last (by decide +kernel)
    (by decide +kernel) (positive [33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_6_49 (P := P) N S ctx phys ga last off low upper

private theorem band_6_52 (r : Route91 P N S) (ga : G.graphDegree = 6)
    (first : 52 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 52) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 52 52 1 46 48 22079 first last (by decide +kernel)
    (by decide +kernel) (positive [51, 52] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_6_52 (P := P) N S ctx phys ga last off low upper

private theorem band_6_53 (r : Route91 P N S) (ga : G.graphDegree = 6)
    (first : 53 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 63) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 53 63 1 46 47 22277 first last (by decide +kernel)
    (by decide +kernel) (positive [52, 53] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_6_53 (P := P) N S ctx phys ga last off low upper

private theorem band_6_64 (r : Route91 P N S) (ga : G.graphDegree = 6)
    (first : 64 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 64) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 64 64 1 46 25 176593 first last (by decide +kernel)
    (by decide +kernel) (positive [63, 64] (by decide +kernel)) ?_
  intro ctx phys off low upper
  exact piece_6_64 (P := P) N S ctx phys ga last off low upper

private theorem band_5_108 (r : Route91 P N S) (ga : G.graphDegree = 5)
    (first : 108 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 3000) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 108 3000 3 50 25 14455 first last (by decide +kernel)
    (by decide +kernel) (positive [105, 106, 107, 108] (by decide +kernel)) ?_
  intro ctx phys off low upper
  have sum := Gate6990.seedDegree_le_axis_sum N.poly
  have h₀ := upper 0
  have h₁ := upper 1
  omega

private theorem band_6_65 (r : Route91 P N S) (ga : G.graphDegree = 6)
    (first : 65 ≤ P.projected.natDegree) (last : P.projected.natDegree ≤ 3000) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  refine band91 r ga 65 3000 1 46 23 194405 first last (by decide +kernel)
    (by decide +kernel) (positive [64, 65] (by decide +kernel)) ?_
  intro ctx phys off low upper
  have sum := Gate6990.seedDegree_le_axis_sum N.poly
  have h₀ := upper 0
  have h₁ := upper 1
  omega

private theorem slope_1 (r : Route91 P N S) (ga : G.graphDegree = 1)
    (large : 39 ≤ P.projected.natDegree) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  by_cases h44 : P.projected.natDegree ≤ 44
  · exact band_1_39 r ga (by omega) h44
  by_cases h48 : P.projected.natDegree ≤ 48
  · exact band_1_45 r ga (by omega) h48
  by_cases h51 : P.projected.natDegree ≤ 51
  · exact band_1_49 r ga (by omega) h51
  by_cases h52 : P.projected.natDegree ≤ 52
  · exact band_1_52 r ga (by omega) h52
  exact band_1_53 r ga (by omega) P.degree

private theorem slope_2 (r : Route91 P N S) (ga : G.graphDegree = 2)
    (large : 39 ≤ P.projected.natDegree) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  by_cases h44 : P.projected.natDegree ≤ 44
  · exact band_2_39 r ga (by omega) h44
  by_cases h48 : P.projected.natDegree ≤ 48
  · exact band_2_45 r ga (by omega) h48
  by_cases h51 : P.projected.natDegree ≤ 51
  · exact band_2_49 r ga (by omega) h51
  by_cases h52 : P.projected.natDegree ≤ 52
  · exact band_2_52 r ga (by omega) h52
  by_cases h63 : P.projected.natDegree ≤ 63
  · exact band_2_53 r ga (by omega) h63
  by_cases h84 : P.projected.natDegree ≤ 84
  · exact band_2_64 r ga (by omega) h84
  by_cases h109 : P.projected.natDegree ≤ 109
  · exact band_2_85 r ga (by omega) h109
  by_cases h134 : P.projected.natDegree ≤ 134
  · exact band_2_110 r ga (by omega) h134
  exact band_2_135 r ga (by omega) P.degree

private theorem slope_3 (r : Route91 P N S) (ga : G.graphDegree = 3)
    (large : 39 ≤ P.projected.natDegree) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  by_cases h44 : P.projected.natDegree ≤ 44
  · exact band_3_39 r ga (by omega) h44
  by_cases h48 : P.projected.natDegree ≤ 48
  · exact band_3_45 r ga (by omega) h48
  by_cases h51 : P.projected.natDegree ≤ 51
  · exact band_3_49 r ga (by omega) h51
  by_cases h52 : P.projected.natDegree ≤ 52
  · exact band_3_52 r ga (by omega) h52
  by_cases h63 : P.projected.natDegree ≤ 63
  · exact band_3_53 r ga (by omega) h63
  by_cases h71 : P.projected.natDegree ≤ 71
  · exact band_3_64 r ga (by omega) h71
  by_cases h84 : P.projected.natDegree ≤ 84
  · exact band_3_72 r ga (by omega) h84
  by_cases h100 : P.projected.natDegree ≤ 100
  · exact band_3_85 r ga (by omega) h100
  by_cases h129 : P.projected.natDegree ≤ 129
  · exact band_3_101 r ga (by omega) h129
  exact band_3_130 r ga (by omega) P.degree

private theorem slope_4 (r : Route91 P N S) (ga : G.graphDegree = 4)
    (large : 39 ≤ P.projected.natDegree) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  by_cases h44 : P.projected.natDegree ≤ 44
  · exact band_4_39 r ga (by omega) h44
  by_cases h48 : P.projected.natDegree ≤ 48
  · exact band_4_45 r ga (by omega) h48
  by_cases h51 : P.projected.natDegree ≤ 51
  · exact band_4_49 r ga (by omega) h51
  by_cases h52 : P.projected.natDegree ≤ 52
  · exact band_4_52 r ga (by omega) h52
  by_cases h63 : P.projected.natDegree ≤ 63
  · exact band_4_53 r ga (by omega) h63
  by_cases h71 : P.projected.natDegree ≤ 71
  · exact band_4_64 r ga (by omega) h71
  by_cases h84 : P.projected.natDegree ≤ 84
  · exact band_4_72 r ga (by omega) h84
  by_cases h100 : P.projected.natDegree ≤ 100
  · exact band_4_85 r ga (by omega) h100
  by_cases h111 : P.projected.natDegree ≤ 111
  · exact band_4_101 r ga (by omega) h111
  exact band_4_112 r ga (by omega) P.degree

private theorem slope_5 (r : Route91 P N S) (ga : G.graphDegree = 5)
    (large : 39 ≤ P.projected.natDegree) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  by_cases h44 : P.projected.natDegree ≤ 44
  · exact band_5_39 r ga (by omega) h44
  by_cases h48 : P.projected.natDegree ≤ 48
  · exact band_5_45 r ga (by omega) h48
  by_cases h51 : P.projected.natDegree ≤ 51
  · exact band_5_49 r ga (by omega) h51
  by_cases h52 : P.projected.natDegree ≤ 52
  · exact band_5_52 r ga (by omega) h52
  by_cases h63 : P.projected.natDegree ≤ 63
  · exact band_5_53 r ga (by omega) h63
  by_cases h64 : P.projected.natDegree ≤ 64
  · exact band_5_64 r ga (by omega) h64
  by_cases h66 : P.projected.natDegree ≤ 66
  · exact band_5_65 r ga (by omega) h66
  by_cases h67 : P.projected.natDegree ≤ 67
  · exact band_5_67 r ga (by omega) h67
  by_cases h71 : P.projected.natDegree ≤ 71
  · exact band_5_68 r ga (by omega) h71
  by_cases h84 : P.projected.natDegree ≤ 84
  · exact band_5_72 r ga (by omega) h84
  by_cases h100 : P.projected.natDegree ≤ 100
  · exact band_5_85 r ga (by omega) h100
  by_cases h105 : P.projected.natDegree ≤ 105
  · exact band_5_101 r ga (by omega) h105
  by_cases h107 : P.projected.natDegree ≤ 107
  · exact band_5_106 r ga (by omega) h107
  exact band_5_108 r ga (by omega) P.degree

private theorem slope_6 (r : Route91 P N S) (ga : G.graphDegree = 6)
    (large : 39 ≤ P.projected.natDegree) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  by_cases h44 : P.projected.natDegree ≤ 44
  · exact band_6_39 r ga (by omega) h44
  by_cases h48 : P.projected.natDegree ≤ 48
  · exact band_6_45 r ga (by omega) h48
  by_cases h51 : P.projected.natDegree ≤ 51
  · exact band_6_49 r ga (by omega) h51
  by_cases h52 : P.projected.natDegree ≤ 52
  · exact band_6_52 r ga (by omega) h52
  by_cases h63 : P.projected.natDegree ≤ 63
  · exact band_6_53 r ga (by omega) h63
  by_cases h64 : P.projected.natDegree ≤ 64
  · exact band_6_64 r ga (by omega) h64
  exact band_6_65 r ga (by omega) P.degree

theorem finish91 (Crt : CRTLift D) (lo : 2390 ≤ M.overhead.toNat)
    (hi : M.overhead.toNat ≤ 2619) (P : Packet F Crt) :
    Γ.card ≤ 274758629620597812 := by
  apply combine P lo hi
  intro G N H J S gp cap large pr live ctl seen lim
  have r : Route91 P N S := ⟨lo,hi,gp,pr,live,ctl,seen,lim⟩
  have pos : 1 ≤ G.graphDegree := (Nat.succ_le_succ (Nat.zero_le _)).trans (le_max_left ..)
  generalize ga : G.graphDegree = a at cap pos
  interval_cases a
  · exact slope_1 r ga large
  · exact slope_2 r ga large
  · exact slope_3 r ga large
  · exact slope_4 r ga large
  · exact slope_5 r ga large
  · exact slope_6 r ga large

#print axioms finish91
end
end Koala6978.Band78A1.MiddleGross6990

namespace Koala6978.Closing
theorem middle91 : Koala6979.Part01.WindowBound 2390 2619 274758629620597812 :=
  Band78A1.MiddleDispatch6990.window_of_finish (fun Crt lo hi P =>
    Band78A1.MiddleGross6990.finish91 Crt (by omega) hi P)
#print axioms middle91
end Koala6978.Closing
