import ProximityPrize.SubmissionLower.Graph88
namespace Band78A1.Early80
set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 6000000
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
open P1_7_4_1 (factorDegree_add)
open Lower6960.HelperPrefix (timesShape scaled_pair)
variable {s t b:Shape} {Q:Jet}
private theorem mem (act:Active I) (du:dual I) {n:ℕ} (hn:0<n)
    (h:orderOn I P n) : toJet P ∈ I := by
  simp only [orderOn,ite_eq_left du,sup_bot_eq] at h
  obtain ⟨a,ha,hs⟩:=h
  exact (act.prime.mem_or_mem ((Ideal.pow_le_self hn.ne' : I^n≤I) hs)).resolve_left ha

private theorem scale (act:Active I) (du:dual I) {n:ℕ} (h:orderOn I P n) (k:ℕ) :
    orderOn I (P^k) (n*k) := by
  simp only [orderOn,ite_eq_left du,sup_bot_eq] at h ⊢
  obtain ⟨a,ha,hs⟩:=h
  refine ⟨a^k,fun he=>ha (act.prime.mem_of_pow_mem k he),?_⟩
  rw [map_pow,←mul_pow,pow_mul]
  exact Ideal.pow_mem_pow hs k


private theorem pair (k:Fin 4) (act:Active I) (du:dual I) (cop:K1_14_3_2.ProperPair P Q)
    (js:s.J≤s.B) (jt:t.J≤t.B) (cs:RowCaps P s) (ct:RowCaps Q t)
    {a r:ℕ} (pa:0<a) (pr:0<r) (hp:orderOn I P a) (hq:orderOn I Q r) :
    a*r*sectionDegree I k ≤ pairCap s t k := by
  let : UniqueFactorizationMonoid Ambient := MvPolynomial.uniqueFactorizationMonoid (Fin 4)
  have hc:IsRelPrime (toJet (P^r)) (toJet (Q^a)):=by
    rw [map_pow,map_pow]
    exact (K1_14_2_2R.toJet_relPrime_of_properPair cop).pow_left.pow_right
  have ar:=Nat.mul_pos pa pr
  have le:=P1_7_4_2.sections (P^r) (Q^a) (timesShape r s) (timesShape a t)
    {I} k ((a*r)*(a*r)) (pow_ne_zero _ cop.left_ne) (pow_ne_zero _ cop.right_ne)
    hc (Nat.mul_le_mul_left r js) (Nat.mul_le_mul_left a jt)
    (Lower6960.PrefixRows.power_caps cop.left_ne cs r)
    (Lower6960.PrefixRows.power_caps cop.right_ne ct a) (Nat.mul_pos ar ar) (by
      intro J hj
      obtain rfl:=Finset.mem_singleton.mp hj
      have hh:=K1_14_2_2_4_4.proof _ _ _ act (a*r) ar (scale act du hp r)
        (by rw [mul_comm];exact scale act du hq a)
      rw [ite_eq_left du,pow_two] at hh
      exact ⟨act,fun _=>hh⟩)
  have sc:pairCap (timesShape r s) (timesShape a t) k=a*r*pairCap s t k:=by
    rw [scaled_pair]
    fin_cases k <;> simp [timesShape,pairCap,Nat.mul_sub,Nat.mul_add,Nat.mul_left_comm,Nat.mul_comm]
  rw [sc,mul_assoc (a*r)] at le
  apply Nat.le_of_mul_le_mul_left _ ar
  simpa only [mass,Finset.sum_singleton] using le




private theorem price (s:Shape) (jb:b.J≤b.B) :
    pairCap s b 0=s.B*b.J+(b.B-b.J)*s.J := by
  change s.B*b.J+b.B*s.J-s.J*b.J=_
  rw [Nat.sub_mul,mul_comm s.J b.J,Nat.add_sub_assoc (Nat.mul_le_mul_right _ jb)]

private theorem add_pair (k:Fin 4) (jb:b.J≤b.B) (nf:f≠0) (nq:Q≠0) :
    pairCap (ownShape (f*Q)) b k = pairCap (ownShape f) b k+pairCap (ownShape Q) b k := by
  fin_cases k
  · change pairCap _ _ 0 = pairCap _ _ 0 + pairCap _ _ 0
    rw [price _ jb,price _ jb,price _ jb]
    simp only [ownShape,factorDegree_add nf nq]
    ring
  all_goals simp [pairCap,ownShape,factorDegree_add nf nq] <;> ring

private theorem cmp_pair (k:Fin 4) (jb:b.J≤b.B) (c:RowCaps P s) :
    pairCap (ownShape P) b k ≤ pairCap s b k := by
  have B : (ownShape P).B≤s.B := (caps_iff _ _).mp c 0
  have J : (ownShape P).J≤s.J := (caps_iff _ _).mp c 1
  have U : (ownShape P).U≤s.U := (caps_iff _ _).mp c 2
  fin_cases k
  · change pairCap _ _ 0 ≤ pairCap _ _ 0
    rw [price _ jb,price _ jb]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ B) (Nat.mul_le_mul_left _ J)
  · exact Nat.add_le_add (Nat.mul_le_mul_right _ U) (Nat.mul_le_mul_left _ J)
  · exact Nat.add_le_add (Nat.mul_le_mul_right _ U) (Nat.mul_le_mul_left _ B)
  · exact Nat.mul_le_mul_right _ U

private theorem tariff (k:Fin 4) (jb:b.J≤b.B)
    (act:Active I) (du:dual I) (nz:P≠0) (cap:RowCaps P s)
    (contact:orderOn I P 17)
    (unit:ℕ)
    (one:∀ f:Jet, Irreducible f → f∣P → ∀ a:ℕ,0<a → orderOn I f a →
      unit*a<pairCap (ownShape f) b k) :
    unit*17 < pairCap s b k := by
  letI := act.prime
  let size (Q:Jet):=pairCap (ownShape Q) b k
  let m:=17
  have h2:m<K1.p:=by decide
  have all (D:Jet) (dvd:D∣P) (n:ℕ) (le:n ≤ m) (test:orderOn I D n)
      (pos:0<n) : unit*n < size D:=by
    induction D using UniqueFactorizationMonoid.induction_on_prime generalizing n with
    | h₁ => exact False.elim (nz (zero_dvd_iff.mp dvd))
    | h₂ v hu =>
      exact False.elim (act.prime.ne_top (Ideal.eq_top_of_isUnit_mem _ (mem act du pos test) (hu.map toJet)))
    | h₃ D f nd pf ih =>
      have fd:f∣P:=(dvd_mul_right _ _).trans dvd
      have qd:D∣P:=(dvd_mul_left _ _).trans dvd
      obtain ⟨a,b',eq,hf,hq⟩:=Aux88.distribute act du f D n (le.trans_lt h2) test
      have ha:0<a → unit*a < size f:=fun h => one f pf.irreducible fd a h hf
      have hb:0<b' → unit*b' < size D:=fun h => ih qd b' (by omega) hq h
      have add:size (f*D)=size f+size D:=add_pair k jb pf.ne_zero nd
      rw [add,←eq,mul_add]
      by_cases hz:a=0
      · rw [hz,mul_zero,zero_add]
        exact (hb (by omega)).trans_le (Nat.le_add_left _ _)
      by_cases hw:b'=0
      · rw [hw,mul_zero,add_zero]
        exact (ha (by omega)).trans_le (Nat.le_add_right _ _)
      exact Nat.add_lt_add (ha (by omega)) (hb (by omega))

  exact (all P (dvd_refl P) 17 le_rfl contact (by decide)).trans_le (cmp_pair k jb cap)

private theorem ordinary_energy (u b:ℕ) (large:158690<u*b+u*b) :
    3*158690<u*461+8260*b:=by
  by_contra! h
  have := Nat.mul_le_mul (by omega:u≤1032) (by omega:b≤57)
  omega

private theorem dualCap (k:Fin 4) (N:ℕ)
    (cases0:(k=0∧N=2355)∨(k=1∧N=41813)∨(k=2∧N=158690))
    (ctx:Context M F D) (fit:BaseFit88 prof) (nc:¬Cut88 R I test88)
    (act:Active I) (clean:R.Clean I) (du:dual I) (lift:Lift88 prof I) :
    sectionDegree I k ≤ N := by
  obtain ⟨nt,compat⟩:=Cut88.extra19 nc
  have P:=free_cap R 19
  by_contra! h
  have sys:System {I} base88:=by
    rcases lift.system fit with sys|low
    · exact sys
    · exact (h.not_ge ((low k).trans (by
        rcases cases0 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide))).elim
  have main:=HelperPrefix.dual_order_of_tests act du (free R 19) 16 (by decide)
    (fun w hw=>nt w (Nat.lt_succ_of_le hw))
  have b : pairCap (freeShape 19) dualBank.shape k ≤ 3*N*17:=by
    rcases cases0 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  apply b.not_gt
  apply tariff k (by decide) act du (free_nz R 19) P main
  intro f ir dvd a pos hf
  have onf := mem act du pos hf
  have uses:UsesSeed f:=by
    by_contra no
    obtain ⟨g,hg⟩:=K1_14_3R.fixed_of_no_seed f no
    change f ∣ (R.slot (helperIdx 19)).out.free 19 at dvd
    rw [(R.fixedFree 19).factorization] at dvd
    rcases ir.prime.dvd_or_dvd dvd with dl | dr
    · exact (clean.1 19).1 (I.mem_of_dvd (map_dvd toJet dl) onf)
    · rw [←hg] at ir dr
      exact (R.fixedFree 19).stripped g ir dr
  by_cases z:f.natDegree=0
  · have c:=divisor_caps (free_nz R 19) P dvd
    have low:Included (ownShape f) (freeShape 19):= (caps_iff _ _).mp c
    have sm : (ownShape f).B<K1.p:=(low 0).trans_lt (by decide)
    obtain ⟨bd,ch⟩:=ordinary act compat ir dvd z sm onf
    have sb:=single (show (chainShape (ownShape f)).J ≤ (chainShape (ownShape f)).B from bd)
      act ir onf (own_J_le_B ir.ne_zero) (own_caps f) ch k
    have ord:=once act du ir uses z ((low 2).trans_lt (by decide)) onf hf
    obtain rfl:a=1:=by omega
    let B:=(ownShape f).B
    let U:=(ownShape f).U
    have cb:B≤437:=low 0
    have cu:U≤7136:=low 2
    have jz:(ownShape f).J=0:=z
    have m:=h.trans_le sb
    rcases cases0 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · change 2355<B*1+B*(ownShape f).J-(ownShape f).J*1 at m
      rw [jz] at m
      omega
    · change 41813<U*1+U*(ownShape f).J at m
      rw [jz] at m
      omega
    · change 158690 < U*B+U*B at m
      rw [mul_one]
      exact ordinary_energy U B m
  have pl:=h.trans_le (sys.single (by decide) (mem_singleton_self I) act ir onf
      (own_J_le_B ir.ne_zero) (own_caps f) k)
  have sup0:=dualSupply0 ctx.lo ctx.hi Crt (word M) ir uses (Nat.pos_of_ne_zero z) (by
    rcases cases0 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl pl
    · exact Or.inr (Or.inl pl)
    · exact Or.inr (Or.inr pl))
  obtain ⟨Q₀,nd₀,c₀,n₀⟩:=Cut88.power dualWide0 (by decide) ctx
    (fun h=>nc (h.mono (by intro j;fin_cases j <;> decide +kernel))) act du (by decide) sup0
  have step:=pair k act du (irreducible_cut ir nd₀) (own_J_le_B ir.ne_zero) (by decide)
      (own_caps f) c₀ pos (by decide) hf n₀
  have pl₂ : N < pairCap (ownShape f) dualBank.shape k :=
    h.trans_le ((Nat.le_mul_of_pos_left _ (Nat.mul_pos pos (by decide : 0<0+1))).trans step)
  have sup2:=dualSupply2 ctx.lo ctx.hi Crt (word M) ir uses (Nat.pos_of_ne_zero z) (by
    rcases cases0 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl pl₂
    · exact Or.inr (Or.inl pl₂)
    · exact Or.inr (Or.inr pl₂))
  obtain ⟨Q,nd,c,n⟩:=Cut88.power dualWide2 (by decide) ctx
    (fun h=>nc (h.mono (by intro j;fin_cases j <;> decide +kernel))) act du (by decide) sup2
  rw [mul_comm (3*N) a,←mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_left h (Nat.mul_pos pos (by decide : 0<3))).trans_le
    (pair k act du (irreducible_cut ir nd) (own_J_le_B ir.ne_zero) (by decide)
      (own_caps f) c pos (by decide) hf n)

theorem dual_bound (ctx:Context M F D) (fit:BaseFit88 prof) (nc:¬Cut88 R I test88)
    (act:Active I) (clean:R.Clean I) (du:dual I) (lift:Lift88 prof I) :
    sectionDegree I 0 ≤ 2355 ∧ sectionDegree I 1 ≤ 41813 ∧ sectionDegree I 2 ≤ 158690:=
  ⟨dualCap 0 2355 (Or.inl ⟨rfl,rfl⟩) ctx fit nc act clean du lift,
    dualCap 1 41813 (Or.inr (Or.inl ⟨rfl,rfl⟩)) ctx fit nc act clean du lift,
    dualCap 2 158690 (Or.inr (Or.inr ⟨rfl,rfl⟩)) ctx fit nc act clean du lift⟩

end Gate88
end
end Band78A1.Early80

