import ProximityPrize.SubmissionLower.Graph88
namespace Band78A1.Early80
set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 480000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false


noncomputable section

open Finset Polynomial
open _root_.Lower6960 _root_.Research6969 Research6966
open Koala6978.Band78A1.Helper5
  (helperBank helperReserve helperCutoff helper_rect_nonzero helper_rect_not_two helper_cutoff_fit
   helper_rect_common_caps)
open Koala6978.Band78A1.WideData
  (count bank freeShape reserve copies helperIdx free_checked cutoff cutoff_fit copies_fit
   terminalShape reserve_small introIndices free_ode_guard free_seed_small reserve_pos contentLimit)
open Koala6978.Band78A1.Wide (TerminalPass SurfacePass terminal_failure)
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)
open Koala6978.Band2429.ExactRank
open K1 (I K p)
open K1_14 (L Shape Jet Seeds FX jetAt seedHasse atX graphEval)
open K1_14_1 (PoleData CRTLift evaluated evaluated_shape MarkResidues nodeL poleProduct)
open K1_14_2 (Ambient toJet jetMarkHom OnJet ODE fixedAt)
open K1_14_2_2 (RowCaps Active dual orderOn FixedPart fixedOn Fits mass mass_mono sectionDegree
  sum_union_le ordinateIncl ODECaps CutCover weight dot emptyCut joinCuts joinCuts_cost sum_dot)
open K1_14_2_2_2 (ordinaryBudget ordinate_eq length_le_mass)
open K1_14_2_2R (chainCompatible)
open K1_14_3 (NoMovingCommon SeedCover joinCovers joinCovers_covers joinCovers_degree joinCovers_points
  Surface Parent)
open P0_10R.Bridge (surfaceOf parent_of_dual)
open P0_10R_1 (seed_projection)
open HelperPrefix (timesShape)
open MainPrefixSource (hasse_at_mark)
open Far6969RescueGeometry (Model Family word OnMark OnSurface contact_at_mark zero_of_contact
  label_injective proper_cut)
open HighCore82258_3 (envelope_caps)
open DifferentialContact (Native)
open PrefixRows (Common Prepared)
open P1_7_4 (ODEGuard Mass massQ massQ_mono dotQ dotQ_mono_mass dotQ_mono_weight dotQ_scale_add
  pairedCap running weightedBill bill_bound bill_bound_with_final final_credit_nonneg
  degreeVector introJump introWeight)
open P1_7_4_1 (SectionGeometry IntroFactors factorDegree factorMass factorMass_mono factorTariff
  weightedDegree tariff_step ordinary_charge residual_tariff collect proper_cover own_J_le_B
  own_caps retained_mass Stripped initial_factors strip irreducible_cut terminal_piece)
open P1_7_4_3 (mix)
open Research6970.Height2313.Lower6960.Prefix6969Rates (curveMarks mem_curveMarks)
open scoped Classical BigOperators
open Koala6978.Band78A1.WideShrink


open Band78A1.C10
open K1_14_3_2 (ProperPair)
open K1_14_2_2_2 (residualBudget)
open P0_10R_1 (section_bound component_height)

open K1_14_2_2_4 (pairCap)
open P1_7_4_1 (caps_iff)
open K1_14_2_2_2_1 (divisor_caps)


open Gate88
open K1_14_2 (UsesSeed)
open Lower6960.HelperSource (WidthGuard cutoffCount)
variable {prof : Profile} {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt}
    {I : Ideal Ambient}


open K1_14 (Equation)
open P1_7_4_1 (ownShape hasse_power)
open K1_14_2_2_4_3 (ordinaryIncl ordinary_contraction)
open K1_14_2_2_2_1 (rowCaps_iff)
namespace Gate88
variable {P f : Jet}

set_option maxSynthPendingDepth 10
set_option backward.isDefEq.respectTransparency true

private theorem hold (ctx:Context M F D) (ini:Initial R)
    (i:Fin 25) (sel:Layer89.boost i) (ok:0 < i.val) (v:helperIdx i=4)
    (scale:reserve i+1 = copies i*81)
    (b:P1_7.Bank) (r N:ℕ)
    (width:Lower6960.HelperSource.WidthGuard b 179516 2394 r)
    (rb:2*r≤b.shape.B) (rs:r+1<K1.p) (rj:r+1≤b.shape.J) (jb:b.shape.J≤b.shape.B)
    (fit:pairCap (freeShape i) b.shape 0 ≤ (reserve i+1)*(r+1)*N)
    (sf:(freeShape i).B ≤ (reserve i+1)*N)
    (sup:∀ {G:Jet}, Irreducible G → UsesSeed G → 0<G.natDegree →
      81*N < K1_14_2_2_2_1.jetDegree G*1255+G.natDegree*4455 → Supply b r Crt (word M) G)
    (mem:I∈ini.live i.val) :
    sectionDegree I 0 ≤ N ∨ Cut88 R I b.shape:=by
  by_cases cut:Cut88 R I b.shape
  · exact Or.inr cut
  left
  rw [Initial.live,ite_eq_left i.isLt] at mem
  obtain ⟨act,du,_,clean⟩:=ini.kept_geom mem
  have pass:=(mem_filter.mp mem).2 i ok le_rfl
  have sm:(freeShape i).B<K1.p:=(free_ode_guard i).small
  have h2:reserve i+1<K1.p:=reserve_small i
  have comp:chainCompatible (free R i) (free R i) I:=(pass.2.2 ⟨sel,Or.inl (by rw [v];decide)⟩).2.1
  have auxstep := Aux88.cut (b:=b.shape) (I:=I) (P:=(R.slot (helperIdx i)).out.free i) (s:=freeShape i)
    (Q:=(R.slot (helperIdx i)).out.helper^copies i) (t:=prof.movingShape i) act du 
  have aux1:=auxstep ((R.slot (helperIdx i)).out.free_ne i)
    (pow_ne_zero (copies i) (R.slot (helperIdx i)).out.helper_ne)
  have aux2:=aux1 ((R.slot (helperIdx i)).out.free_caps i)
  have aux22:=aux2 ((R.slot (helperIdx i)).out.moving_caps i)
  have aux23:=aux22 (R.fixedFree i)
  have aux24:=aux23 (clean.1 i).1
  have aux3:=aux24 ((R.slot (helperIdx i)).out.no_moving i) comp (reserve i+1) (r+1) N (Nat.succ_pos (reserve i)) h2
  have aux4:=aux3 (Nat.succ_pos r) rs pass.1.1 pass.1.2.1 sm (free_seed_small i) (free_ode_guard i).jb
  refine aux4 (R.valid.moving_ode_guard i).jb jb fit sf rj (free_ode_guard i).jpos ?_
  intro f ir _ us pos big
  apply Cut88.power (G:=f) width rb ctx cut act du (Nat.lt_of_succ_lt rs)
  apply sup (G:=f) ir us pos
  change (reserve i+1)*N < K1_14_2_2_2_1.jetDegree f * (copies i*(prof.helperShape (helperIdx i)).J) +
    copies i * (prof.helperShape (helperIdx i)).B * f.natDegree -
    f.natDegree * (copies i * (prof.helperShape (helperIdx i)).J) at big
  rw [v,R.valid.aux_fit.1,R.valid.aux_fit.2,scale] at big
  by_contra! no
  have ub:=Nat.mul_le_mul_left (copies i) no
  rw [←mul_assoc] at ub
  apply big.not_ge
  refine le_trans ?_ ub
  apply Nat.sub_le_iff_le_add.mpr
  exact le_of_eq (by ring)

def late (prof:Profile) (i:ℕ) : Bool :=
  if i=22 then true else (i==23 || i==24)
def lateBank (i:ℕ) : P1_7.Bank :=
  if i=22 then s22Bank else if i=23 then s23Bank else s24Bank
def lateN (i:ℕ) : ℕ :=
  if i=22 then 244 else if i=23 then 235 else 229
def lateChain (i:ℕ) : Shape :=
  chainShape (if i=22 then freeShape 22 else if i=23 then freeShape 23 else freeShape 24)
theorem holds (ctx:Context M F D) (ini:Initial R) {i:ℕ} (yes:late prof i = true)
    (m:I∈ini.live i) :
    sectionDegree I 0 ≤ lateN i ∨ Cut88 R I (lateBank i).shape:=by
  have seq:i=22∨i=23∨i=24:=by
    unfold late at yes
    split at yes
    · exact Or.inl (by assumption)
    · exact Or.inr (by simpa using yes)
  rcases seq with rfl|rfl|rfl
  · exact hold ctx ini 22 (by decide) (by decide) (by decide) (by decide) s22Bank 33 244 s22Wide
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (fun ir us pos big => s22Supply ctx.lo ctx.hi Crt (word M) ir us pos (lt_trans (by decide : 81*216<81*244) big)) m
  · exact hold ctx ini 23 (by decide) (by decide) (by decide) (by decide) s23Bank 69 235 s23Wide
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (fun ir us pos big => s23Supply ctx.lo ctx.hi Crt (word M) ir us pos (lt_trans (by decide : 81*215<81*235) big)) m
  · exact hold ctx ini 24 (by decide) (by decide) (by decide) (by decide) s24Bank 63 229 s24Wide
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (fun ir us pos big => s24Supply ctx.lo ctx.hi Crt (word M) ir us pos (lt_trans (by decide : 81*200<81*229) big)) m
end Gate88
end
end Band78A1.Early80

