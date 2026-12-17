import ProximityPrize.SubmissionLower.GateBig92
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
namespace GateBig92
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


private theorem on0 {P : Jet} (act:Active I) (pn:P≠0) (pi:toJet P∈I) :
    ∃ f : Jet, Irreducible f ∧ f ∣ P ∧ toJet f ∈ I := by
  induction P using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (pn rfl).elim
  | h₂ v hu =>
    exact False.elim (act.prime.ne_top (Ideal.eq_top_of_isUnit_mem _ pi (hu.map toJet)))
  | h₃ D f nd pf ih =>
    rw [map_mul] at pi
    rcases act.prime.mem_or_mem pi with fi|di
    · exact ⟨f,pf.irreducible,dvd_mul_right ..,fi⟩
    obtain ⟨g,ir,d,m⟩:=ih nd di
    exact ⟨g,ir,d.trans (dvd_mul_left ..),m⟩

private theorem seed0 (clean:R.Clean I) (i:Fin 25) (ir:Irreducible f)
    (dvd:f∣free R i) (onf:toJet f∈I) : UsesSeed f := by
  by_contra no
  obtain ⟨g,hg⟩:=K1_14_3R.fixed_of_no_seed f no
  change f ∣ (R.slot (helperIdx i)).out.free i at dvd
  rw [(R.fixedFree i).factorization] at dvd
  rcases ir.prime.dvd_or_dvd dvd with dl | dr
  · exact (clean.1 i).1 (I.mem_of_dvd (map_dvd toJet dl) onf)
  · rw [←hg] at ir dr
    exact (R.fixedFree i).stripped g ir dr


private theorem ordinary0 (nc:¬Cut88 R I test88)
    (act:Active I) (clean:R.Clean I) (du:dual I)
    (ir:Irreducible f) (dvd:f∣free R 0)
    (onf:toJet f∈I) (z:f.natDegree=0) :
    sectionDegree I 0 ≤ 204 ∧ sectionDegree I 1 ≤ 2258 ∧ sectionDegree I 2 ≤ 252810 := by
  have c := divisor_caps (free_nz R 0) (free_cap R 0) dvd
  have low:Included (ownShape f) (freeShape 0):= (caps_iff _ _).mp c
  have sm : (ownShape f).B<K1.p:=(low 0).trans_lt (by decide)
  have cp:=Cut88.compat (R:=R) (I:=I) 0 (fun h => nc (h.mono (by intro j;fin_cases j <;> decide +kernel)))
  obtain ⟨bd,ch⟩:=ordinary act cp ir dvd z sm onf
  have sb:=single (show (chainShape (ownShape f)).J ≤ (chainShape (ownShape f)).B from bd)
    act ir onf (own_J_le_B ir.ne_zero) (own_caps f) ch
  have jz:(ownShape f).J=0:=z
  refine ⟨?_,?_,?_⟩
  · refine (sb 0).trans ?_
    change (ownShape f).B*1+(ownShape f).B*(ownShape f).J-(ownShape f).J*1 ≤ _
    rw [jz,mul_zero,zero_mul,add_zero,Nat.sub_zero,mul_one]
    exact (low 0).trans (by decide)
  · refine (sb 1).trans ?_
    change (ownShape f).U*1+(ownShape f).U*(ownShape f).J ≤ _
    rw [jz,mul_zero,add_zero,mul_one]
    exact (low 2).trans (by decide)

  · by_contra! h
    obtain ⟨nt,compat⟩:=Cut88.extra19 nc
    have test:=HelperPrefix.dual_order_of_tests act du (free R 19) 16 (by decide)
      (fun w hw=>nt w (Nat.lt_succ_of_le hw))
    have cap : pairCap (freeShape 19) (freeShape 0) 2 ≤ 252810*17:=by decide +kernel
    apply cap.not_gt
    apply tariff 2 (by decide) act du (free_nz R 19) (free_cap R 19) test
    intro g gi gd a pa ga
    have gm:=mem act du pa ga
    by_cases gf:g∣f
    · have gs:=seed0 clean 19 gi gd gm
      have gz:g.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_le_of_dvd gf ir.ne_zero).trans z.le)
      have gc:=divisor_caps ir.ne_zero c gf
      have gl:Included (ownShape g) (freeShape 0):=(caps_iff _ _).mp gc
      have small:(ownShape g).U<K1.p:=(gl 2).trans_lt (by decide)
      have ord:=once act du gi gs gz small gm ga
      obtain rfl:a=1:=by omega
      obtain ⟨w,r⟩:=ordinary act compat gi gd gz ((gl 0).trans_lt (by decide)) gm
      have up:=single (show (chainShape (ownShape g)).J ≤ (chainShape (ownShape g)).B from w)
        act gi gm (own_J_le_B gi.ne_zero) (own_caps g) r 2
      rw [mul_one]
      exact h.trans_le (up.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (gl 0))
        (Nat.mul_le_mul_right _ (gl 2))))
    · have h1:orderOn I f 1:=⟨1,act.prime.one_notMem,by
        rw [one_mul,pow_one];exact Submodule.mem_sup_left onf⟩
      have m:=pair 2 act du (irreducible_cut gi gf) (own_J_le_B gi.ne_zero) (by decide)
        (own_caps g) c pa (by decide) ga h1
      rw [mul_one] at m
      rw [mul_comm]
      exact (Nat.mul_lt_mul_of_pos_left h pa).trans_le m

private theorem powers91 (k:Fin 4) (N:ℕ)
    (cases0:(k=0∧N=2688)∨(k=1∧N=62340)∨(k=2∧N=252810))
    (ctx:Context M F D) (nc:¬Cut88 R I test88)
    (act:Active I) (du:dual I)
    (sys:System {I} baseBig92) (ir:Irreducible f) (uses:UsesSeed f)
    (dvd:f∣free R 0) (onf:toJet f∈I) (z:0<f.natDegree) :
    sectionDegree I k ≤ N := by
  by_contra! h
  have cap:=divisor_caps (free_nz R 0) (free_cap R 0) dvd
  have h1:orderOn I f 1:=⟨1,act.prime.one_notMem,by
    rw [one_mul,pow_one];exact Submodule.mem_sup_left onf⟩
  have pl:=h.trans_le (sys.single (by decide) (mem_singleton_self I) act ir onf
      (own_J_le_B ir.ne_zero) (own_caps f) k)
  have sup:=dualSupply ctx.lo ctx.hi Crt (word M) ir uses z (by
    rcases cases0 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl pl
    · exact Or.inr (Or.inl pl)
    · exact Or.inr (Or.inr pl))
  obtain ⟨Q0,nd0,c0,n0⟩:=Cut88.power dualWide (by decide) ctx
    (fun h=>nc (h.mono (by intro j;fin_cases j <;> decide +kernel))) act du (by decide) sup
  have step3 : 1 * N < pairCap (ownShape f) dualBank.shape k := by
    have b:=pair k act du (irreducible_cut ir nd0) (own_J_le_B ir.ne_zero) (by decide)
      (own_caps f) c0 (by decide) (by decide) h1 n0
    rw [one_mul] at b
    exact (Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 1)).trans_le b
  have sup3:=d3Supply ctx.lo ctx.hi Crt (word M) ir uses z (by
    rcases cases0 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl step3
    · exact Or.inr (Or.inl step3)
    · exact Or.inr (Or.inr step3))
  obtain ⟨Q3,nd3,c3,n3⟩:=Cut88.power d3Wide (by decide) ctx
    (fun h=>nc (h.mono (by intro j;fin_cases j <;> decide +kernel))) act du (by decide) sup3
  have step16 : 4 * N < pairCap (ownShape f) dualBank.shape k := by
    have b:=pair k act du (irreducible_cut ir nd3) (own_J_le_B ir.ne_zero) (by decide)
      (own_caps f) c3 (by decide) (by decide) h1 n3
    rw [one_mul] at b
    exact (Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 4)).trans_le b
  have sup16:=d16Supply ctx.lo ctx.hi Crt (word M) ir uses z (by
    rcases cases0 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl step16
    · exact Or.inr (Or.inl step16)
    · exact Or.inr (Or.inr step16))
  obtain ⟨Q16,nd16,c16,n16⟩:=Cut88.power d16Wide (by decide) ctx
    (fun h=>nc (h.mono (by intro j;fin_cases j <;> decide +kernel))) act du (by decide) sup16
  have fin : 16 * N < pairCap (ownShape f) dualBank.shape k := by
    have b:=pair k act du (irreducible_cut ir nd16) (own_J_le_B ir.ne_zero) (by decide)
      (own_caps f) c16 (by decide) (by decide) h1 n16
    rw [one_mul] at b
    exact (Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 16)).trans_le b
  have bnd : pairCap (freeShape 0) dualBank.shape k < 16*(N+1):=by
    rcases cases0 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  have b:=pair k act du (irreducible_cut ir nd16) (own_J_le_B ir.ne_zero) (by decide)
    (own_caps f) c16 (by decide) (by decide) h1 n16
  rw [one_mul] at b
  exact bnd.not_ge ((Nat.mul_le_mul_left 16 h).trans (b.trans (cmp_pair k (by decide) cap)))

theorem dual_bound (ctx:Context M F D) (fit:BaseFitBig92 prof) (nc:¬Cut88 R I test88)
    (act:Active I) (clean:R.Clean I) (du:dual I) (lift:Lift88 prof I) :
    sectionDegree I 0 ≤ 2688 ∧ sectionDegree I 1 ≤ 62340 ∧ sectionDegree I 2 ≤ 252810:=by
  rcases lift.systemBig92 fit with sys|low
  · have nt:Native I 1 (free R 0):=by
      by_contra fail
      obtain ⟨C,c,d,z⟩:=PrefixStage.failed_contact (free_cap R 0) fail
      exact nc ⟨C,enlarge (by intro j;fin_cases j <;> decide +kernel) c,d,
        fun γ m _ => z _ _ (R.main_contact 0 γ m).1⟩
    obtain ⟨f,ir,dvd,onf⟩:=on0 act (free_nz R 0) (nt [] (by decide))
    by_cases z:f.natDegree=0
    · obtain ⟨x,y,z2⟩:=ordinary0 nc act clean du ir dvd onf z
      exact ⟨x.trans (by decide),y.trans (by decide),z2⟩
    have q:=seed0 clean 0 ir dvd onf
    have run:=fun k n d=>powers91 k n d ctx nc act du sys ir q dvd onf (Nat.pos_of_ne_zero z)
    exact ⟨run 0 2688 (Or.inl ⟨rfl,rfl⟩),run 1 62340 (Or.inr (Or.inl ⟨rfl,rfl⟩)),run 2 252810 (Or.inr (Or.inr ⟨rfl,rfl⟩))⟩
  exact ⟨(low 0).trans (by decide), (low 1).trans (by decide), (low 2).trans (by decide)⟩

theorem dual132 (ctx:Context M F D) (fit:BaseFitBig92 prof) (nc:¬Cut88 R I test88)
    (act:Active I) (clean:R.Clean I) (du:dual I) (lift:Lift88 prof I) :
    24228*(sectionDegree I 0)+632*(sectionDegree I 1)+178*(sectionDegree I 2) ≤ 132303136:=by
  rcases lift.systemBig92 fit with sys|low
  · have nt:Native I 1 (free R 0):=by
      by_contra fail
      obtain ⟨C,c,d,z⟩:=PrefixStage.failed_contact (free_cap R 0) fail
      exact nc ⟨C,enlarge (by intro j;fin_cases j <;> decide +kernel) c,d,
        fun γ m _ => z _ _ (R.main_contact 0 γ m).1⟩
    obtain ⟨f,ir,dvd,onf⟩:=on0 act (free_nz R 0) (nt [] (by decide))
    by_cases z:f.natDegree=0
    · obtain ⟨x0,x1,x2⟩:=ordinary0 nc act clean du ir dvd onf z
      omega
    have uses:=seed0 clean 0 ir dvd onf
    have hp:=Nat.pos_of_ne_zero z
    have cap:=divisor_caps (free_nz R 0) (free_cap R 0) dvd
    have h1:orderOn I f 1:=⟨1,act.prime.one_notMem,by
        rw [one_mul,pow_one];exact Submodule.mem_sup_left onf⟩
    by_contra! h
    have pl (k:Fin 4):=sys.single (by decide) (mem_singleton_self I) act ir onf
      (own_J_le_B ir.ne_zero) (own_caps f) k
    have l0:=pl 0
    have l1:=pl 1
    have l2:=pl 2
    have step0 : 132303136 < 24228*(pairCap (ownShape f) baseBig92 0)+632*(pairCap (ownShape f) baseBig92 1)+178*(pairCap (ownShape f) baseBig92 2) := by omega
    have test0:=dualSupply132 ctx.lo ctx.hi Crt (word M) ir uses hp step0
    obtain ⟨Q0,nd0,c0,n0⟩:=Cut88.power dualWide (by decide) ctx
      (fun h=>nc (h.mono (by intro j;fin_cases j <;> decide +kernel))) act du (by decide) test0
    have row0 (k:Fin 4) : 1 * sectionDegree I k ≤ pairCap (ownShape f) dualBank.shape k :=by
      have b:=pair k act du (irreducible_cut ir nd0) (own_J_le_B ir.ne_zero) (by decide)
        (own_caps f) c0 (by decide) (by decide) h1 n0
      rw [one_mul] at b
      exact b
    clear l0 l1 l2
    have l0:=row0 0
    have l1:=row0 1
    have l2:=row0 2
    have step1 : 132303136 < 24228*(pairCap (ownShape f) dualBank.shape 0)+632*(pairCap (ownShape f) dualBank.shape 1)+178*(pairCap (ownShape f) dualBank.shape 2) := by omega
    have test1:=d3Supply132 ctx.lo ctx.hi Crt (word M) ir uses hp step1
    obtain ⟨Q1,nd1,c1,n1⟩:=Cut88.power d3Wide (by decide) ctx
      (fun h=>nc (h.mono (by intro j;fin_cases j <;> decide +kernel))) act du (by decide) test1
    have row1 (k:Fin 4) : 4 * sectionDegree I k ≤ pairCap (ownShape f) dualBank.shape k :=by
      have b:=pair k act du (irreducible_cut ir nd1) (own_J_le_B ir.ne_zero) (by decide)
        (own_caps f) c1 (by decide) (by decide) h1 n1
      rw [one_mul] at b
      exact b
    clear l0 l1 l2
    have l0:=row1 0
    have l1:=row1 1
    have l2:=row1 2
    have step2 : 529212544 < 24228*(pairCap (ownShape f) dualBank.shape 0)+632*(pairCap (ownShape f) dualBank.shape 1)+178*(pairCap (ownShape f) dualBank.shape 2) := by omega
    have test2:=d16Supply132 ctx.lo ctx.hi Crt (word M) ir uses hp step2
    obtain ⟨Q2,nd2,c2,n2⟩:=Cut88.power d16Wide (by decide) ctx
      (fun h=>nc (h.mono (by intro j;fin_cases j <;> decide +kernel))) act du (by decide) test2
    have row2 (k:Fin 4) : 16 * sectionDegree I k ≤ pairCap (ownShape f) dualBank.shape k :=by
      have b:=pair k act du (irreducible_cut ir nd2) (own_J_le_B ir.ne_zero) (by decide)
        (own_caps f) c2 (by decide) (by decide) h1 n2
      rw [one_mul] at b
      exact b
    clear l0 l1 l2
    have l0:=row2 0
    have l1:=row2 1
    have l2:=row2 2
    have bound : 24228*pairCap (freeShape 0) dualBank.shape 0
        +632*pairCap (freeShape 0) dualBank.shape 1+178*pairCap (freeShape 0) dualBank.shape 2
        ≤16*132303136:= by decide +kernel
    have m0:=l0.trans (cmp_pair 0 (by decide) cap)
    have m1:=l1.trans (cmp_pair 1 (by decide) cap)
    have m2:=l2.trans (cmp_pair 2 (by decide) cap)
    omega
  have tight:24228*tiny88 0 +632*tiny88 1+178*tiny88 2 ≤132303136:=by decide +kernel
  have m0:=low 0
  have m1:=low 1
  have m2:=low 2
  omega
end GateBig92
end
end Band78A1.Early80
