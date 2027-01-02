import ProximityPrize.SubmissionLower.ShiftDominant20
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3600000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000
section
/-! Uniform rational rates for all stated 1097..5588 windows.
The two tests are respectively at full gain and zero gain. -/
noncomputable section
namespace ahk.Shift
open Geo (gdD)
open dRo.dTh (bb9)
open bd8.bd9 (gf4 gg5 gg3)
theorem gf2(a b e:ℚ)(hb:0≤b)(hd:b≤a)(he:977/1000≤e):
  max (89/10*b) ((2*(2*(107/100)+e)*a+2*e*(107/100)^2*b)/((107/100)*e^2)) ≤
   89/10*max b (932/1000*a-246/1000*(a-b)):=by
 have he':0<e:=by linarith
 have h₁:2*(2*(107/100)+e)≤(89/10)*(686/1000)*(107/100)*e^2:=by
  linarith only[he,sq_nonneg (e-977/1000)]
 have h₂:2*(2*(107/100)+e)+2*e*(107/100)^2≤(89/10)*(932/1000)*(107/100)*e^2:=by
  linarith only[he,sq_nonneg (e-977/1000)]
 refine max_le (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) ?_
 refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
 rw[div_le_iff₀ (by positivity:0<(107/100:ℚ)*e^2)]
 linarith only[mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hd),
  mul_le_mul_of_nonneg_right h₂ hb]
def gc4(h l w:ℕ):Prop:=
 1000000*((9832+h)*l+57037*w+768727)≤23*129*bb9
theorem gc4.raw{h l w:ℕ}(p:gc4 h l w)(hw:w≤l)(hh:h≤5588):
  1000000*gf4 178276 (131071+h) (gdD true l w)≤23*129*bb9:=
 (Nat.mul_le_mul_left _ (gg4 hw hh)).trans p
theorem gf3{l:ℕ}(h:1000000*l≤23*129*bb9):
  977/1000≤1-(1000*(l:ℚ))/(129*(bb9:ℚ)):=by
 have h₀:(1000000:ℚ)*l≤23*129*bb9:=by exact_mod_cast h
 norm_num[bb9] at h₀ ⊢
 linarith only[h₀]
end ahk.Shift
end
end
section
/- Derived from the revised 71.20 window proof in RevisedSky012/013.
   All old declarations are retained. -/
namespace a6I.aae
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical Polynomial
open a6C (L a7X)
open dZX.dZY (hasse2)
open dRo.dTh (bb9 dVZ bdH gdz Poly3Z toPoly3Z)
open bd8.dTf (dTg geX gfj gfk gfy gfl
 ggl)
open bd8.gfi (gfe gf8 ggd gfN gf9
 gga ggb gfY
 ggc gge ggf)
open ge2 ge3 gfm gfn gfo
 gfq ge0 gfs geW gfh
open geU (gf7 gft gfu bcS)
open geV gfa geY geZ
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open a6J.a6M (p σ)
open bd8.bd9 (ge8 dTi ge9)
open a6I.Curve (Model Family gfG gf6 gf5)
open bd8.bd9 (gf4)
variable(W:aj0){C:Ideal bdH}{D:ℕ}
lemma gfT(τ:ℕ)(hτ:0<τ)(M:Model)(jet:K→Fin 4→dVZ)
  (h₃:∀γ,jet γ 3=algebraMap L[X] dVZ (Polynomial.C (algebraMap K L (M.label γ))))
  (L0:dTg)(hC:Witness C D)(hs:gdA C W.front)
  (heps:1000000*gf4 178276 (131071+M.gfZ.toNat) L0≤23*129*bb9)
  (hG_pos:0<Divisor.deg (RatFunc L) (ge5 L (ge1 C hC))
   (gfz (RatFunc L) (ge5 L (ge1 C hC))))
  (Γ_C:Finset K)
  (hprep:gff W jet Γ_C (bd8.bd9.gf4 178276 (131071+M.gfZ.toNat) L0))
  (hΓ_vanish:∀γ∈Γ_C, ∀f∈C,MvPolynomial.aeval (jet γ) f=0)
  (v_of:K→IsDedekindDomain.HeightOneSpectrum (gfb (RatFunc L) (ge4 L (ge1 C hC))))
  (hv_under:∀γ∈Γ_C,(v_of γ).asIdeal.under (RatFunc L)[X] =
   Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
    Set (RatFunc L)[X]))
  (hv_le:∀γ∈Γ_C, ∀p:bdH,(v_of γ).valuation (ge4 L (ge1 C hC)) (gfC hC p)≤1)
  (hv_lt:∀γ∈Γ_C, ∀p:bdH,(v_of γ).valuation (ge4 L (ge1 C hC))
   (gfC hC p-algebraMap (RatFunc L) (ge4 L (ge1 C hC))
    (gft (MvPolynomial.aeval (jet γ) p)))<1):
  (Γ_C.card:ℚ)≤89/10 *
   max ((W.weight hC:ℚ)-(gfw W hC τ:ℚ))
     (932/1000*(W.weight hC:ℚ)-246/1000*(gfw W hC τ:ℚ)):=by
 let k_deg:ℕ:=131071+M.gfZ.toNat
 have ha_pos_z:1≤Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC):=
  W.weight_pos hC
 let a:ℕ:=(Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC)).toNat
 have ha_cast:(a:ℤ)=Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC):=
  Int.toNat_of_nonneg (by omega)
 have ha_pos:1≤a:=by omega
 obtain⟨Q,amJ,hfactor⟩:=hprep
 let S_fin:=agu hC Q
 have hne_S:S_fin.Nonempty:=gfW W hC amJ
 have h0_S:∀m∈S_fin,m≠0:=fun _ hm=>gfV hC Q hm
 have hmiss_bound:=gfO W τ hτ M jet hs hC Γ_C v_of hv_under hv_le hv_lt
 obtain⟨hb0_nn,hG_le⟩:=gfU W hs hC amJ
 let S_fin_sw:Finset (gfr L (ge1 C hC)):=S_fin
 let hneZ:(S_fin_sw.image (toFX L (gfr L (ge1 C hC)))).Nonempty:=hne_S.image _
 let Δ_Z:=gfQ (RatFunc L) (ge5 L (ge1 C hC))
  (S_fin_sw.image (toFX L (gfr L (ge1 C hC)))) hneZ
 let b_0:ℕ:=(Divisor.deg (RatFunc L) (ge5 L (ge1 C hC)) Δ_Z).toNat
 have hb0_cast:(b_0:ℤ)=Divisor.deg (RatFunc L) (ge5 L (ge1 C hC)) Δ_Z:=
  Int.toNat_of_nonneg hb0_nn
 let Γ_rat:Finset K:=Γ_C.filter fun γ=>
  Place.deg (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))=1
 let Γ_miss:Finset K:=Γ_C.filter fun γ=>
  Place.deg (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))≠1
 have hcard_split:Γ_rat.card+Γ_miss.card=Γ_C.card:=
  Finset.card_filter_add_card_filter_not _
 obtain⟨S,_,hnef,hAA,hBB,hAB_eq,_,_,hRA_eq,hRB_eq,hnoX,hnoZ⟩:=
  gfE (C:=L) (K:=ge1 C hC) (ge1.ggg C hC)
 have hAB_pos:0< inter S (gfo.gf0 S) (gfo.gf1 S):=by
  rw[hAB_eq,ge1.gfH C hC];have:=hC.deg_pos;omega
 have hG_S_pos:0< inter S (gfB S) (gfo.gf1 S):=by
  rw[hRB_eq];exact hG_pos
 have hDA_le:inter S (gfP S S_fin hne_S) (gfo.gf0 S)≤(a:ℤ):=by
  rw[gfR S hnoX S_fin hne_S,
   gfX W hC amJ,ha_cast]
 have hDB_eq:inter S (gfP S S_fin hne_S) (gfo.gf1 S)=(b_0:ℤ):=by
  rw[gfS S hnoZ S_fin hne_S];exact hb0_cast.symm
 have hG_S_le:inter S (gfB S) (gfo.gf1 S)≤2*(b_0:ℤ):=by
  rw[hRB_eq,hb0_cast];exact hG_le
 have hcredit:=gfx W hC hs τ
 have hRA_nn:0≤Divisor.deg (RatFunc L) (ge4 L (ge1 C hC))
   (gfz (RatFunc L) (ge4 L (ge1 C hC))):=by
  unfold Divisor.deg
  rw[Finsupp.sum]
  exact Finset.sum_nonneg fun P _=>
   mul_nonneg (gfA (RatFunc L) (ge4 L (ge1 C hC)) P) (Nat.cast_nonneg _)
 let b:=(W.weight hC-gfw W hC τ).toNat
 have hb_cast:(b:ℤ)=W.weight hC-gfw W hC τ:=
  Int.toNat_of_nonneg (by omega)
 have hmiss_S:2*(Γ_miss.card:ℤ) +
   inter S (gfB S) (gfo.gf0 S)≤2*(b:ℤ):=by
  rw[hRA_eq,hb_cast]
  exact hmiss_bound
 let z_of:K→ L:=fun γ=>algebraMap K L (M.label γ)
 have hz_inj:Set.InjOn z_of Γ_rat:=fun γ₁ _ γ₂ _ h=>by
  have hlbl:M.label γ₁=M.label γ₂:=(algebraMap K L).injective h
  unfold Model.label at hlbl
  exact sub_left_inj.mp hlbl
 let C_pair:K→{ D:S.toProjModel.gfg // ge6 S D }:=fun γ=>
  (gfJ S hnoX).symm (Sum.inl (v_of γ))
 let C_i:K→ S.toProjModel.gfg:=fun γ=>(C_pair γ).1
 have hG_lift:∀γ∈Γ_rat,ge7 S (z_of γ) (C_i γ):=fun γ hγ=>by
  have hγC:γ∈Γ_C:=(Finset.mem_filter.mp hγ).1
  have hdeg1:Place.deg (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))=1:=
   (Finset.mem_filter.mp hγ).2
  constructor
  · rw[gfK S hnoX (C_pair γ),Equiv.apply_symm_apply]
    have hfx_eq:
      toFX L (ge1 C hC) (zk L (ge1 C hC)-algebraMap L (ge1 C hC) (z_of γ)) =
      gfC hC (MvPolynomial.X (3:Fin 4)) -
       algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (RatFunc.C (z_of γ)):=by
     rw[map_sub,gfD hC];rfl
    rw[hfx_eq]
    have hlt:=hv_lt γ hγC (MvPolynomial.X (3:Fin 4))
    have h3:gft
      (MvPolynomial.aeval (jet γ) (MvPolynomial.X (R:=dVZ) (3:Fin 4))) =
      RatFunc.C (z_of γ):=by
     rw[MvPolynomial.aeval_X,h₃ γ]
     change gft
      (algebraMap (Polynomial L) dVZ (Polynomial.C (z_of γ)))=RatFunc.C (z_of γ)
     rw[gfu];rfl
    rw[h3] at hlt
    have hne:gfC hC (MvPolynomial.X (3:Fin 4)) -
      algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (RatFunc.C (z_of γ))≠0:=by
     rw[gfD hC]
     have hrew:
       algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC))
        (RatFunc.X:RatFunc (RatFunc L)) -
       algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (RatFunc.C (z_of γ)) =
       algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC))
        (RatFunc.X-RatFunc.C (RatFunc.C (z_of γ))):=by
      rw[map_sub];congr 1
     rw[hrew]
     refine(map_ne_zero_iff _
      (gfG (algebraMap (RatFunc (RatFunc L))
       (ge4 L (ge1 C hC))))).mpr ?_
     rw[←RatFunc.algebraMap_X, ←RatFunc.algebraMap_C, ←map_sub]
     exact(map_ne_zero_iff _
      (IsFractionRing.injective (RatFunc L)[X] (RatFunc (RatFunc L)))).mpr
      (Polynomial.X_sub_C_ne_zero (RatFunc.C (z_of γ)))
    change Place.val (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ)) _<1 at hlt
    rw[Place.ggk (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ)) hne,
     ←WithZero.exp_zero,WithZero.exp_lt_exp] at hlt
    omega
  · rw[gfL S hnoX (C_i γ) (C_pair γ).2,
     Equiv.apply_symm_apply,hdeg1];rfl
 have hpoly_lift:∀γ∈Γ_rat, ∃g:L[X],
   (∃m₀∈S_fin, ∃hm₀:m₀∈(C_i γ).1,IsLocalRing.residue (C_i γ).1 ⟨m₀,hm₀⟩≠0) ∧
   (∀m∈S_fin, ∃(q:L[X])(hmC:m∈(C_i γ).1)(hXC:Xk L (ge1 C hC)∈(C_i γ).1),
    q.natDegree≤bd8.bd9.gf4 178276 k_deg L0 ∧
    IsLocalRing.residue (C_i γ).1 ⟨m,hmC⟩ =
     Polynomial.aeval (IsLocalRing.residue (C_i γ).1 ⟨Xk L (ge1 C hC),hXC⟩)
      (g*q)):=by
  intro γ hγ
  have hγC:γ∈Γ_C:=(Finset.mem_filter.mp hγ).1
  obtain⟨g,hfact⟩:=hfactor γ hγC
  refine⟨g, ?_, ?_⟩
  · obtain⟨P_idx,hidx,p,hp_ne,hev_eq⟩:=aj0.gfF amJ hfact
    let m₀:ge1 C hC:=ge1.gfI C hC P_idx
    have hm₀_ne:m₀≠0:=by
     intro h0
     have hmemC:P_idx∈C:=by
      rw[←ge1.gfM C hC,RingHom.mem_ker];exact h0
     have hev0:MvPolynomial.aeval (jet γ) P_idx=0:=hΓ_vanish γ hγC P_idx hmemC
     rw[hev_eq] at hev0
     exact hp_ne ((map_eq_zero_iff _ (IsFractionRing.injective L[X] dVZ)).mp hev0)
    have hm₀_S:m₀∈S_fin:=
     Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hidx,hm₀_ne⟩
    have hx_le:Place.val (RatFunc L) (ge4 L (ge1 C hC))
      (gfJ S hnoX (C_pair γ)) (toFX L (ge1 C hC) m₀)≤1:=by
     rw[Equiv.apply_symm_apply];exact hv_le γ hγC P_idx
    have hx_lt:Place.val (RatFunc L) (ge4 L (ge1 C hC))
      (gfJ S hnoX (C_pair γ))
      (toFX L (ge1 C hC) m₀ -
       algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (algebraMap L[X] (RatFunc L) p))<1:=by
     rw[Equiv.apply_symm_apply]
     have h:=hv_lt γ hγC P_idx
     rw[hev_eq,gfu] at h
     exact h
    obtain⟨hm₀C,hXC,hres⟩:=gf6 S hnoX (C_pair γ) m₀ p hx_le hx_lt
    refine⟨m₀,hm₀_S,hm₀C, ?_⟩
    rw[hres]
    exact gf5 S (C_pair γ) p hp_ne hXC
  · intro m hm
    obtain⟨P_idx,hP_poly,rfl⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hm).1
    obtain⟨q,hq_deg,hev_eq⟩:=hfact _ hP_poly
    have hx_le:Place.val (RatFunc L) (ge4 L (ge1 C hC))
      (gfJ S hnoX (C_pair γ))
      (toFX L (ge1 C hC) (ge1.gfI C hC P_idx))≤1:=by
     rw[Equiv.apply_symm_apply]
     exact hv_le γ hγC P_idx
    have hx_lt:Place.val (RatFunc L) (ge4 L (ge1 C hC))
      (gfJ S hnoX (C_pair γ))
      (toFX L (ge1 C hC) (ge1.gfI C hC P_idx) -
       algebraMap (RatFunc L) (ge4 L (ge1 C hC))
        (algebraMap L[X] (RatFunc L) (g*q)))<1:=by
     rw[Equiv.apply_symm_apply]
     have h:=hv_lt γ hγC P_idx
     rw[hev_eq,gfu] at h
     exact h
    obtain⟨hmC,hXC,hres⟩:=
     gf6 S hnoX (C_pair γ) _ (g*q) hx_le hx_lt
    exact⟨q,hmC,hXC,hq_deg,hres⟩
 have hp_pos:0<ringChar L:=by rw[gf7];decide
 have heps_char:1000*gf4 178276 k_deg L0<129*ringChar L:=by
  rw[gf7]
  unfold k_deg
  unfold bb9 at heps ⊢
  omega
 have hcore:=gfv hnoX hnoZ (ge1.ggg C hC) hnef hAA hBB hAB_pos
  hG_S_pos hp_pos S_fin hne_S h0_S a b_0 hDA_le hDB_eq hG_S_le (gf4 178276 k_deg L0)
  heps_char Γ_rat z_of C_i hz_inj hG_lift hpoly_lift b Γ_miss.card (107/100) (by norm_num) hmiss_S
 rw[hcard_split,gf7] at hcore
 change (a:ℤ)=W.weight hC at ha_cast
 have hc:(a:ℚ)=W.weight hC:=by exact_mod_cast ha_cast
 have hd:(b:ℚ)=(W.weight hC:ℚ)-(gfw W hC τ:ℚ):=by exact_mod_cast hb_cast
 have hba:(b:ℚ)≤a:=by exact_mod_cast (show b≤a by omega)
 have he:=hcore.trans (ahk.Shift.gf2 _ _ _ (Nat.cast_nonneg _) hba
  (ahk.Shift.gf3 heps))
 rw[hc,hd,sub_sub_cancel] at he
 exact he
end
end a6I.aae
end
section
/- Derived from the revised 71.20 window proof in RevisedSky012/013.
   All old declarations are retained. -/
namespace a6I.aae
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical Polynomial
open a6C (L a7X)
open dZX.dZY (hasse2)
open dRo.dTh (bb9 dVZ bdH gdz Poly3Z toPoly3Z)
open bd8.dTf (dTg geX gfj gfk gfy gfl
 ggl)
open bd8.gfi (gfe gf8 ggd gfN gf9
 gga ggb gfY
 ggc gge ggf)
open ge2 ge3 gfm gfn gfo
 gfq ge0 gfs geW gfh
open geU (gf7 gft gfu bcS)
open geV gfa geY geZ
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open a6J.a6M (p σ)
open bd8.bd9 (ge8 dTi ge9)
open a6I.Curve (Model Family ggU)
open bd8.bd9 (gf4)
variable(W:aj0){C:Ideal bdH}{D:ℕ}
theorem gg2(τ:ℕ)(hτ:0<τ)(M:Model){Γ:Finset K}
  (F:Family M Γ)(hoh_lo:0≤M.gfZ)(hoh_hi:M.gfZ≤5588)
  (jet:K→Fin 4→dVZ)(h₀:∀γ,jet γ 0 =
   algebraMap L[X] dVZ (a7X (F.scalar γ)))
  (h₃:∀γ,jet γ 3=algebraMap L[X] dVZ (Polynomial.C (algebraMap K L (M.label γ))))
  (L0:dTg)(hC:Witness C D)(hs:gdA C W.front)
  (heps:1000000*gf4 178276 (131071+M.gfZ.toNat) L0≤23*129*bb9)
  (Γ_C:Finset K)(hΓ_sub:Γ_C⊆Γ)
  (hΓ_vanish:∀γ∈Γ_C, ∀f∈C,MvPolynomial.aeval (jet γ) f=0)
  (hprep:Γ_C.card≤1∨gff W jet Γ_C (bd8.bd9.gf4 178276 (131071+M.gfZ.toNat) L0)):
  (Γ_C.card:ℚ)≤89/10*gfy C (1,0,0,0) ∨
  (Γ_C.card:ℚ)≤89/10 *
   max ((W.weight hC:ℚ)-(gfw W hC τ:ℚ))
     (932/1000*(W.weight hC:ℚ)-246/1000*(gfw W hC τ:ℚ)):=by
 let W₀:=aj0.jet (1,0,0,0) (by decide)
 have hw₀:gfy C (1,0,0,0)=(W₀.weight hC:ℚ):=
  aj0.ggV hC (by unfold geX;decide) (by decide)
 by_cases hsmall:Γ_C.card≤1
 · left
   rw[hw₀]
   have hwe:(1:ℚ)≤(W₀.weight hC:ℚ):=by exact_mod_cast W₀.weight_pos hC
   have hc:(Γ_C.card:ℚ)≤1:=by exact_mod_cast hsmall
   linarith only[hc,hwe]
 replace hprep:=hprep.resolve_left hsmall
 have hΓ_empty:Γ_C≠ ∅ := by
  intro hh
  simp[hh] at hsmall
 obtain⟨γ_def,hγ_def⟩:=Finset.nonempty_iff_ne_empty.mpr hΓ_empty
 have hex_place:∀γ∈Γ_C,
   ∃v:IsDedekindDomain.HeightOneSpectrum (gfb (RatFunc L) (ge4 L (ge1 C hC))),
    v.asIdeal.under (RatFunc L)[X] =
     Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
      Set (RatFunc L)[X]) ∧
    (∀p:bdH,v.valuation (ge4 L (ge1 C hC)) (gfC hC p)≤1) ∧
    (∀p:bdH,v.valuation (ge4 L (ge1 C hC))
     (gfC hC p-algebraMap (RatFunc L) (ge4 L (ge1 C hC))
      (gft (MvPolynomial.aeval (jet γ) p)))<1):=
  fun γ hγ=>ggU hC (jet γ) (hΓ_vanish γ hγ)
   (algebraMap K L (M.label γ)) (h₃ γ)
 let v_of:K→IsDedekindDomain.HeightOneSpectrum (gfb (RatFunc L) (ge4 L (ge1 C hC))):=
  fun γ=>if hγ:γ∈Γ_C then (hex_place γ hγ).choose else (hex_place γ_def hγ_def).choose
 have hv_under:∀γ∈Γ_C,(v_of γ).asIdeal.under (RatFunc L)[X] =
   Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
    Set (RatFunc L)[X]):=
  fun γ hγ=>by dsimp only[v_of];rw[dite_eq_left hγ];exact(hex_place γ hγ).choose_spec.1
 have hv_le:∀γ∈Γ_C, ∀p:bdH,
   (v_of γ).valuation (ge4 L (ge1 C hC)) (gfC hC p)≤1:=
  fun γ hγ=>by dsimp only[v_of];rw[dite_eq_left hγ];exact(hex_place γ hγ).choose_spec.2.1
 have hv_lt:∀γ∈Γ_C, ∀p:bdH,(v_of γ).valuation (ge4 L (ge1 C hC))
   (gfC hC p-algebraMap (RatFunc L) (ge4 L (ge1 C hC))
    (gft (MvPolynomial.aeval (jet γ) p)))<1:=
  fun γ hγ=>by dsimp only[v_of];rw[dite_eq_left hγ];exact(hex_place γ hγ).choose_spec.2.2
 have hG_nn:0≤Divisor.deg (RatFunc L) (ge5 L (ge1 C hC))
   (gfz (RatFunc L) (ge5 L (ge1 C hC))):=by
  unfold Divisor.deg;rw[Finsupp.sum]
  exact Finset.sum_nonneg fun P _=>
   mul_nonneg (gfA (RatFunc L) (ge5 L (ge1 C hC)) P) (Nat.cast_nonneg _)
 by_cases hG0:Divisor.deg (RatFunc L) (ge5 L (ge1 C hC))
   (gfz (RatFunc L) (ge5 L (ge1 C hC)))=0
 · have hv_z:∀γ∈Γ_C,Place.val (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))
     (gfC hC (MvPolynomial.X (3:Fin 4)) -
      algebraMap (RatFunc L) (ge4 L (ge1 C hC))
       (RatFunc.C (algebraMap K L (M.label γ))))<1:=fun γ hγ=>by
    have h:=hv_lt γ hγ (MvPolynomial.X (3:Fin 4))
    have h3:gft
      (MvPolynomial.aeval (jet γ) (MvPolynomial.X (R:=dVZ) (3:Fin 4))) =
      RatFunc.C (algebraMap K L (M.label γ)):=by
     rw[MvPolynomial.aeval_X,h₃ γ]
     change gft
      (algebraMap (Polynomial L) dVZ (Polynomial.C (algebraMap K L (M.label γ)))) =
      RatFunc.C (algebraMap K L (M.label γ))
     rw[gfu];rfl
    rw[h3] at h;exact h
   have hv_Y:∀γ∈Γ_C,Place.val (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))
     (gfC hC (MvPolynomial.X (0:Fin 4)) -
      algebraMap (RatFunc L) (ge4 L (ge1 C hC))
       (algebraMap L[X] (RatFunc L) (a7X (F.scalar γ))))<1:=fun γ hγ=>by
    have h:=hv_lt γ hγ (MvPolynomial.X (0:Fin 4))
    have h0:gft
      (MvPolynomial.aeval (jet γ) (MvPolynomial.X (R:=dVZ) (0:Fin 4))) =
      algebraMap L[X] (RatFunc L) (a7X (F.scalar γ)):=by
     rw[MvPolynomial.aeval_X,h₀ γ]
     change gft
      (algebraMap (Polynomial L) dVZ (a7X (F.scalar γ)))=_
     exact gfu _
    rw[h0] at h;exact h
   left
   rw[hw₀]
   exact agJ W₀ M F hoh_lo hoh_hi hC hG0 Γ_C hΓ_sub (fun γ=>Sum.inl (v_of γ)) hv_z hv_Y
 right
 exact gfT W τ hτ M jet h₃ L0 hC hs heps
  (lt_of_le_of_ne hG_nn (Ne.symm hG0)) Γ_C hprep hΓ_vanish v_of hv_under hv_le hv_lt
end
end a6I.aae
noncomputable section
namespace a6I
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open dRo.dTh (bb9 dVZ bdH)
open bd8.bd9 (dTi ge9)
open bd8.dTf (dTg geX gfy)
open Curve aae
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
theorem Input.ggW(τ:ℕ)(hτ:0<τ)(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  {k:ℕ}(hk₀:B.natDegree-a≤k)(hk₁:k≤5588)
  (keep:ggT){L0:dTg}{C:Ideal bdH}(hk:Admissible keep L0)
  (hch:geX L0)(hp:1≤L0.1)
  (heps:1000000*bd8.bd9.gf4 178276 (131071+k) L0≤23*129*bb9)
  {D:ℕ}(hC:Witness C D)(hspan:gdA C (Slice L0))
  (hv:∀z∈Γ, ∀f∈C,MvPolynomial.eval (ggX keep g z) f=0):
  (Γ.card:ℚ)≤89/10*gfy C (1,0,0,0) ∨
  (Γ.card:ℚ)≤89/10 *
   max (gfy C L0-(gfw (aj0.jet L0 hp) hC τ:ℚ))
     (932/1000*gfy C L0-246/1000*(gfw (aj0.jet L0 hp) hC τ:ℚ)):=by
 let fam:Family (model r k) t:={
  scalar:=g
  aqL:=fun z hz=>
   { bad:=⟨marks r (g z),h.akt z hz⟩
     ggZ:=by
      right
      have h₀:=h.degree z hz
      simp only[model]
      omega
     gg0:=fun i hi=>(Finset.mem_filter.mp hi).2 }
  distinct:=h.inj }
 have hm:(model r k).gfZ.toNat=k:=by simp[model]
 have hs:0≤(model r k).gfZ:=by simp[model]
 have ht:(model r k).gfZ≤5588:=by
  simp only[model]
  omega
 rw[aj0.ggV hC hch hp]
 refine gg2 (aj0.jet L0 hp) τ hτ _ fam hs ht
  (gg1 keep _ fam) (fun _=>rfl) (fun _=>rfl) L0 hC
  (by rwa[aj0.gdH]) (by rwa[hm]) Γ hΓ ?_
  (ggY keep _ fam hs ht L0 hch hp hk Γ hΓ)
 intro z hz f hf
 have hj:gg1 keep _ fam z=ggX keep g z:=by
  simp only[gg1,fam,model,Model.label,sub_zero]
  rfl
 rw[hj]
 exact hv z hz f hf
end a6I
end
end
section
/-! The alternative from the physical sample chart, retaining the gain and the
    same physical witness throughout the expensive branch. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Shift
open Module Submodule MvPolynomial baw.baA abk.Geometry
open ahk.Geo ahk.Parameter ahk.avW ahk.Height
open dRo.dTh (bdH Poly3Z gdz)
open bd8.dTf (dTg geX ghQ ghX gfy)
open bd8.bd9 (gf4)
open a6I.aae
open ghP.Curve (ggT Admissible ggX)
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical Pointwise
variable{E:Type} [Field E][Algebra Ω E][Algebra dVZ E][IsScalarTower dVZ Ω E]
  [Algebra gdz E][IsScalarTower dVZ gdz E]{y:Fin 3→E}
  {D τ:ℕ}
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]
  [Algebra gdz (Generic 1)][IsScalarTower gdz (Generic 1) E]
  {J:Ideal R}{f:R →ₐ[Ω] E}{c:Ω}{r:I→K}{G F:a5j}{t Γ:Finset K}
  {B V:Polynomial K}{a k:ℕ}{w:K}{u:ggT}{s:dTg}{W:System}
theorem gdX(p:Data J f y (ggX u G) Γ)
  (h:a6I.Input r G t B V F a w)(hΓ:Γ⊆t)
  (hFloor:B.natDegree-a≤k)(hTop:k≤5588)
  (hseed:avW.seed E=src E c)(hn:finrank (Generic 1) E<bb9)
  (h0:Transcendental dVZ (y 0))(hτ:0<τ)
  (hk:Admissible u s)(hch:geX s)(hp:1≤ s.1)
  (heps:1000000*gf4 178276 (131071+k) s≤23*129*bb9)
  (hy:∀i,y i=0∨Finsupp.single i 1∈Slice s)
  (hu:y 0∈gdh.map f.toLinearMap)(hU:2*mixed J [gdh]≤mixed J [W])
  (hW:amg W)(hw:∀m∈Slice s,avW.value y m∈W.map f.toLinearMap)
  (hspan:∀q,aeval (R:=Generic 1) y q∈space (Generic 1) y (Slice s)):
  (Γ.card:ℚ)≤6*mixed J [W] ∨
  ∃(D:ℕ) (hc:Witness (curve y) D),
    dcu Ω y (Slice s) ∧
    let δ:=aaK hc (aj0.jet s hp).aFk τ
    10/89*(Γ.card:ℚ)≤ max (mixed J [W]-δ) (932/1000*mixed J [W]-246/1000*δ):=by
 rcases p.alternative hseed hn h0 (ghX ..) (ghQ ..) hy hW hw hspan
  with hl|hr
 · exact .inl hl
 obtain⟨D,hc⟩:=(ghT hr.core).witness
 rcases a6I.Input.ggW τ hτ h hΓ hFloor hTop ⟨u.first,u.second⟩ hk hch hp heps hc hr.gd1 p.evaluation with hs|hs
 · left
   linarith only[hU,hs,ghW y hr p.toChart hu,gdM (Flow.gdW gdi) p.small]
 right
 refine⟨D,hc,hr,?_⟩
 have hA:gfy (curve y) s≤mixed J [W]:=by
  apply hr.cap p.toChart hch hW
  apply ghS
  rw[←ghU]
  rintro _ ⟨m,hm,rfl⟩
  rw[ghV]
  exact hw _ hm
 rw[ghR] at hs
 dsimp only
 refine le_trans (b:=max (gfy (curve y) s-aaK hc (aj0.jet s hp).aFk τ)
  (932/1000*gfy (curve y) s-246/1000*aaK hc (aj0.jet s hp).aFk τ)) ?_ ?_
 · linarith only[hs]
 exact max_le_max (sub_le_sub hA le_rfl) (sub_le_sub
  (mul_le_mul_of_nonneg_left hA (by norm_num:(0:ℚ)≤932/1000)) le_rfl)
end ahk.Shift
end
end
section
/-! Single-curve pricing on a proper polar component, using the actual
    s20shearE packet and a certificate made entirely of rational numbers. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Shift
open Module Submodule MvPolynomial Geo Geo.Flow baw baw.baA abk.Geometry
open ahk.Parameter ahk.avW
open dRo.dTh (gdz bdH)
open a6I.aae
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical Pointwise
variable{C J:Ideal R}{H P:R}{l w d D h:ℕ}
  {m n x y j₁ z r d₂ ρ q b₀ G₂ N:ℚ}
  {E:Type} [Field E][Algebra Ω E][Algebra (Generic 1) E]
  [IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]{f:R →ₐ[Ω] E}
  [Algebra dVZ E][IsScalarTower dVZ Ω E][Algebra gdz E]
  [IsScalarTower dVZ gdz E]{c:Ω}{Q:Finset bdH}
  {G:a5j}{s:K}{Γ t:Finset K}
theorem gdQ(b:gc5 C H P m n)(hc:gc9 C)
  (hv:0<bbi H)(hle:C≤J)(hP:P∈J)(hp:J.IsPrime)(hd:dim J=1)
  (hf:Fibre (apx true J) f)(hu:gdy J 0)(hs:gdy J 3)
  (hj:gdJ (apx true J)≤j₁)
  (hx:(bbh H:ℚ)≤x)(hy:(bbi H:ℚ)≤y)
  (hl:(l:ℚ)+1=2*m)(hw:(w:ℚ)+1=2*n)(h₀:1≤w)(h₁:w≤l)
  (hseed:avW.seed E=Parameter.src E c)
  (hready:dcu Ω (jet f (pick (gdD true l w))) (Slice (gdD true l w)))
  (hZ:Witness (avW.curve (jet f (pick (gdD true l w)))) D)
  (hQ:(aj0.jet (gdD true l w) (show 1≤l from h₀.trans h₁)).gdG Q)
  (hpay:N≤ max (gdI (apx true J) m n-aaK hZ Q (bbf H))
   (932/1000*gdI (apx true J) m n-246/1000*aaK hZ Q (bbf H)))
  (ep:gdx (gdp m n x y) (2*m+4*n-12) (shape m n j₁) z r d₂ ρ q b₀ G₂)
  (hzu:2*z≤2*m-2*n)(hzv:z≤2*n-1)
  (hq:932/1000≤q)(hb:b₀≤246/1000):
  N+ρ*(total C H m n x y-gdI (apx true J) m n) ≤
   total C H m n x y-G₂*bbf H/2:=by
 obtain⟨hX,hm,hg⟩:=gdL b hc hp hd hs hle hP hx hy ep.z0 hzu hzv
 have hv':=gdF b hc hv hle hp hd hf hu hs hj hx hy hl hw h₀ h₁ hseed hready hZ hQ
 have ht:(0:ℚ)<bbf H:=by exact_mod_cast gdB b.branch hc
 have hsp:gdA (curve (jet f (pick (gdD true l w))))
   (aj0.jet (gdD true l w) (show 1≤l from h₀.trans h₁)).front:=by
  rw[aj0.gdH];exact hready.gd1
 have ha:=aN1 hZ hsp hQ (bbf H)
 have hdim:=(gdT hp hd hs true).le
 have hA:0≤gdI (apx true J) m n:=
  add_nonneg
   (mul_nonneg (by linarith only[b.order]) (gdM (gdW gdi) hdim))
   (mul_nonneg (by linarith only[hw,Nat.cast_nonneg (α:=ℚ) w])
    (gdM (gdW (gdo ..)) hdim))
 exact ep.sound ht hX ha hv' hm hg (hpay.trans (max_le_max le_rfl
  (sub_le_sub (mul_le_mul_of_nonneg_right hq hA) (mul_le_mul_of_nonneg_right hb ha))))
theorem gdN(b:gc5 C H P m n)(hc:gc9 C)
  (hv:0<bbi H)(hle:C≤J)(hP:P∈J)(hp:J.IsPrime)(hd:dim J=1)
  (hu:gdy J 0)(hs:gdy J 3)
  (hz:On G s J Γ)(p:gc8 G s t h)(hlow:1097≤h)(hhigh:h≤5588)(hΓ:Γ⊆t)
  (hj:gdJ (apx true J)≤j₁)
  (hx:(bbh H:ℚ)≤x)(hy:(bbi H:ℚ)≤y)
  (hl:(l:ℚ)+1=2*m)(hw:(w:ℚ)+1=2*n)(h₀:1≤w)(h₁:w≤l)(h₂:2≤l)
  (heps:gc4 h l w)
  (ep:gdx (gdp m n x y) (2*m+4*n-12) (shape m n j₁) z r d₂ ρ q b₀ G₂)
  (hzu:2*z≤2*m-2*n)(hzv:z≤2*n-1)
  (hq:932/1000≤q)(hb:b₀≤246/1000):
  (Γ.card:ℚ)≤6*gdI (apx true J) m n ∨
  10/89*(Γ.card:ℚ)+ρ*(total C H m n x y-gdI (apx true J) m n) ≤
   total C H m n x y-G₂*bbf H/2:=by
 have hdim:=gdT hp hd hs true
 have ad3:=gdY hdim.le h₁ hl hw
 have hU:2*mixed (apx true J) [gdh]≤mixed (apx true J) [aBV l w 0 0]:=by
  rw[ad3];exact gd2 hdim.le h₂ hl hw
 have hsmall:=(gdK hp hd hs true).trans_lt (b.small hp hd hle hP)
 obtain⟨r',B,V,F,a,hI,he⟩:=p.input hlow hhigh
 apply gd4 (show(apx true J).IsPrime from hp.comap _) hdim (gdV hs true)
 intro E _ _ _ _ _ f hf
 rw[hf.degree] at hsmall
 apply gd5 E (Parameter.trans (Geo.label s))
 intro _ _ _ _ _ _ hseed
 have hspan:=gdU b hv hp hd hs hle hP hf hl hw
 have h0:Transcendental dVZ (f (MvPolynomial.X 0)):=
  Transcendental.restrictScalars (algebraMap dVZ Ω).injective
   (gdC hf.acv (gdR hu))
 have he₁:=gdE true h₁
 have hi:1≤(gdD true l w).1:=h₀.trans h₁
 have hdeg:finrank (Generic 1) E<bb9:=by exact_mod_cast hsmall
 have htest:=gdX (gdS hf hdim.le hz hseed l w) hI hΓ he hhigh hseed
  hdeg h0 (gdB b.branch hc) (gdP _) he₁ hi (heps.raw h₁ hhigh)
  (gdO f he₁ hi) (gd3 f) hU (gdZ ..) (gd0 f l w) hspan
 rw[ad3] at htest
 rcases htest with hcheap | ⟨D,hZ,hready,hpay⟩
 · exact .inl hcheap
 exact .inr (gdQ b hc hv hle hP hp hd hf hu hs hj hx hy hl hw h₀ h₁ hseed hready
  hZ (Q:=(aj0.jet (gdD true l w) hi).aFk) rfl hpay ep hzu hzv hq hb)
end ahk.Shift
end
end
section
/-! Concavity reduces the whole support triangle to three endpoint tests. -/
noncomputable section
namespace ahk.Shift
variable{b r s p:dZS}{m n x y stop t a z:ℚ}
private def Chord(a x z u v w:ℚ):Prop:=
 (z-x)*u+(x-a)*w≤(z-a)*v
private theorem gez(h:a≤x)(h':x≤z)(p:dZS):
  Chord a x z (p.size a y) (p.size x y) (p.size z y):=by
 unfold Chord dZS.size
 have hu:=sub_nonneg.mpr h
 have hv:=sub_nonneg.mpr h'
 have hw:=sub_nonneg.mpr (h.trans h')
 rw[mul_min_of_nonneg _ _ hw]
 apply le_min
 · apply(add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hv)
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hu)).trans
   linarith only[mul_nonneg (mul_nonneg hv hu) hw]
 apply(add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) hv)
   (mul_le_mul_of_nonneg_left (min_le_right _ _) hu)).trans
 exact le_of_eq (by ring)
private theorem diagonal(p:dZS)(x:ℚ):p.size x x=x*(p.d+3-x):=by
 unfold dZS.size
 exact min_eq_left (le_of_eq (by ring))
private theorem gey(h:a≤x)(h':x≤z)(p:dZS):
  Chord a x z (p.size a a) (p.size x x) (p.size z z):=by
 unfold Chord
 simp only[diagonal]
 linarith only[mul_nonneg (mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr h))
  (sub_nonneg.mpr (h.trans h'))]
private theorem antitone(hp:p.OK m n t)(hy:y≤n):
  p.size m n≤p.size m y:=by
 apply min_le_min le_rfl
 linarith only[mul_nonneg (sub_nonneg.mpr hy)
  (show 0≤2*m-((p.d:ℚ)-p.v+1)-y-n by linarith only[hp.slope,hy])]
private theorem interpolate{u v w i j k:ℚ}
  (hu:gex b r s m n stop u i)(hw:gex b r s m n stop w k)
  (h:a≤x)(h':x≤z)(hz:a<z)
  (hj:(z-a)*count m n v j=(z-x)*count m n u i+(x-a)*count m n w k)
  (hc:∀p:dZS,Chord a x z (p.size u i) (p.size v j) (p.size w k)):
  gex b r s m n stop v j:=by
 have h₁:=hc b
 have h₂:=hc r
 have h₃:=hc s
 unfold Chord at h₁ h₂ h₃
 have hx:=sub_nonneg.mpr h
 have hy:=sub_nonneg.mpr h'
 constructor
 · apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hz.le)
   rcases lt_or_eq_of_le h' with h'|h'
   · linarith only[hj,h₁,h₂,mul_lt_mul_of_pos_left hu.1 (sub_pos.mpr h'),
      mul_le_mul_of_nonneg_left hw.1.le hx]
   have hz':a<x:=h' ▸ hz
   linarith only[hj,h₁,h₂,mul_lt_mul_of_pos_left hw.1 (sub_pos.mpr hz'),
    mul_le_mul_of_nonneg_left hu.1.le hy]
 apply le_of_mul_le_mul_left _ (sub_pos.mpr hz)
 linarith only[hj,h₃,mul_le_mul_of_nonneg_left hu.2 hy,mul_le_mul_of_nonneg_left hw.2 hx]
theorem geA{β ρ₀ ρ:ℚ}(hb:b.OK m n β)(hr:r.OK m n ρ₀)
  (hs:s.OK m n ρ)(h₁:gex b r s m n stop 1 1)
  (h₂:gex b r s m n stop n n)(h₃:gex b r s m n stop m n)
  (hY:1≤y)(hX:y≤x)(hx:x≤ m)(hy:y≤n)(hm:n≤ m):
  gex b r s m n stop x y:=by
 have hdiag:gex b r s m n stop y y:=by
  rcases lt_or_eq_of_le (hY.trans hy) with h|h
  · exact interpolate h₁ h₂ hY hy h (by unfold count;ring) (gey hY hy)
  rwa[show y=1 by linarith only[hY,hy,h]]
 have htop:gex b r s m n stop m y:=by
  have h:=geB le_rfl hy (show 0≤n by linarith only[hY,hy]) hm
  exact⟨h.trans_lt (h₃.1.trans_le (add_le_add (antitone hb hy) (antitone hr hy))),
   h.trans (h₃.2.trans (add_le_add le_rfl (antitone hs hy)))⟩
 rcases lt_or_eq_of_le (hX.trans hx) with h|h
 · exact interpolate hdiag htop hX hx h (by unfold count;ring) (gez hX hx)
 exact(show x=y by linarith only[hX,hx,h]) ▸ hdiag
end ahk.Shift
end
end
section
/-! Apply a rank ticket to one expensive curve and price the rest by a cropped slab. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Shift
open Module Geo Geo.Flow baw baw.baA abk.Geometry ahk.Dual
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{C J:Ideal R}{H P:R}{m n δ A B ρ j:ℚ}{G:a5j}{s:K}
  {Γ t:Finset K}{h:ℕ}{Φ:Phase}{L:List (Ideal R)}
  {b:dZS}{M N l w:ℕ}
def ggL(m n A ρ j:ℚ):Prop:=
 ∃z R d₂:ℚ,2*z≤2*m-2*n∧z≤2*n-1 ∧
  gdx (gdp m n m n) (2*m+4*n-12) (shape m n j)
   z R d₂ ρ (932/1000) (246/1000) (gdp m n m n-A)
theorem gda.ggR{β:ℚ}(hβ:7/10≤β)(a:gda C H P m n G s Γ t h Φ L)(hy:0<bbi H)
  (hl:(l:ℚ)+1=2*m)(hw:(w:ℚ)+1=2*n)(h₀:1≤w)(h₁:w≤l)(h₂:2≤l)
  (heps:gc4 h l w)(ht:ggL m n A ρ j)
  (hJ:J∈L)(he:β*gdI J m n<due G s Γ J)(hj:gdJ J≤j):
  due G s Γ J+ρ*(total C H m n m n-gdI J m n)≤residual C H m n A:=by
 obtain⟨hp,hle,hP,hd⟩:=a.div.has J hJ
 obtain⟨hs,hu⟩:=a.agu hJ hy (by linarith only[hβ]) he
 obtain⟨z,r,d₂,hz,hz',ep⟩:=ht
 have hny:1≤n:=le_trans (by exact_mod_cast hy) a.law.height
 have hpc:=gib hp hd hs a.law.order (by linarith only[hny])
 have nn:=ggN hd.le
 rcases gdN a.law a.full hy hle hP hp hd hu hs (gic G s Γ J)
  a.aqR a.arY.low a.arY.high ((gie ..).trans a.sub)
  ((gdK hp hd hs true).trans hj) a.law.width a.law.height hl hw h₀ h₁ h₂ heps
  ep hz hz' le_rfl le_rfl with hc|hc
 · unfold due at he
   linarith only[hc,hpc,he,nn,mul_le_mul_of_nonneg_right hβ (gia hd hny a.law.order),
    gia hd hny a.law.order]
 unfold due residual
 linarith only[hc,nn,mul_le_mul_of_nonneg_left hpc ep.r0]
end ahk.Shift
end
end
section
noncomputable section
namespace ahk.Shift
open Module Geo Geo.Flow baw baw.baA abk.Geometry ahk.Dual
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
/-- Rows following the first interval of a polar bill. The lower endpoint
    is excluded in order to preserve the strict inequalities used by the crops. -/
inductive ggK(m n A top:ℚ) (b r:dZS):ℚ→ Prop where
 | done {lo:ℚ} (finished:top≤lo):ggK m n A top b r lo
 | more {lo hi ρ:ℚ} {v:dZS}
   (hr:1/8≤ρ∧ρ≤1)(hv:v.OK m n ρ)
   (hc:gex b r v m n lo 1 1∧gex b r v m n lo n n∧gex b r v m n lo m n)
   (ht:ggL m n A ρ hi)(next:ggK m n A top b r hi):
   ggK m n A top b r lo
theorem ggK.choose{m n A top lo:ℚ}{b r:dZS}
  (aTI:ggK m n A top b r lo){j:ℚ}(hlo:lo<j)(htop:j≤top):
  ∃lo' hi ρ v,lo'<j∧j≤hi∧(1/8≤ρ∧ρ≤1)∧v.OK m n ρ ∧
   (gex b r v m n lo' 1 1∧gex b r v m n lo' n n∧gex b r v m n lo' m n) ∧
   ggL m n A ρ hi:=by
 induction aTI with
 | done h=>exact(not_lt_of_ge (htop.trans h) hlo).elim
 | @more l hi ρ v hr hv hc ht next ih=>
  by_cases hj:j≤hi
  · exact⟨l,hi,ρ,v,hlo,hj,hr,hv,hc,ht⟩
  exact ih (lt_of_not_ge hj)
structure gc7(m n A:ℚ):Prop where
 ready:3≤2*m
 data:∃(β ρ:ℚ) (b r:dZS) (first top:ℚ),
  (7/10≤β∧β≤1)∧(1/8≤ρ∧ρ≤1)∧β*gdp m n m n≤A ∧
  b.OK m n β∧r.OK m n ρ∧count m n m n≤top ∧
  (gex b r r m n top 1 1∧gex b r r m n top n n∧gex b r r m n top m n) ∧
  ggL m n A ρ first∧ggK m n A top b r first
private theorem ggP{ι:Type*}{L:List ι}{j:ι→ℚ}
  (hj:∀i∈L,0≤j i){i:ι}(hi:i∈L):j i≤(L.map j).sum:=by
 induction L with
 | nil=>simp at hi
 | cons w L ih=>
  have h:=hj w List.mem_cons_self
  have ht:∀i∈L,0≤j i:=fun k hk=>hj k (List.mem_cons_of_mem _ hk)
  rw[List.map_cons,List.sum_cons]
  rcases List.mem_cons.mp hi with rfl|hi
  · apply le_add_of_nonneg_right
    apply List.sum_nonneg
    intro a ha
    obtain⟨k,hk,rfl⟩:=List.mem_map.mp ha
    exact ht _ hk
  exact(ih ht hi).trans (le_add_of_nonneg_left h)
/-- The selected line can use any certified interval. All other line bills
    are then paid at the single rate supplied by that interval. -/
private theorem ggO{ι:Type*}{L:List ι}{f c j:ι→ℚ}
  {T H g β:ℚ}(hβ:0≤β)(hf:∀i∈L,0≤j i)
  (hc:(L.map c).sum≤T)(hj:(L.map j).sum≤H)(hdisc:β*T≤g)
  (hsteps:∀i∈L,β*c i<f i→j i≤H→ ∀S:List ι,
   (∀k∈S,k∈L)→(∀k∈S,j i+j k≤H) →
   ∃ρ:ℚ,0≤ρ∧(∀k∈S,f k≤ρ*c k)∧f i+ρ*(T-c i)≤g):
  (L.map f).sum≤g:=by
 by_cases h:∀i∈L,f i≤β*c i
 · exact(ggQ h).trans ((mul_le_mul_of_nonneg_left hc hβ).trans hdisc)
 push Not at h
 obtain⟨i,hi,he⟩:=h
 have hsingle:=(ggP hf hi).trans hj
 obtain⟨U,V,rfl⟩:=List.append_of_mem hi
 let S:=U++V
 have split (k:ι→ℚ):((U++i::V).map k).sum=k i+(S.map k).sum:=by
  simp only[S,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
  ring
 have hs:∀k∈S,k∈U++i::V:=by
  intro k hk
  simp only[S,List.mem_append,List.mem_cons] at *
  tauto
 have htail:∀k∈S,j i+j k≤H:=by
  intro k hk
  rw[split j] at hj
  exact(add_le_add le_rfl (ggP (fun w hw=>hf _ (hs w hw)) hk)).trans hj
 obtain⟨ρ,hρ,hp,hw⟩:=hsteps i hi he hsingle S hs htail
 rw[split c] at hc
 rw[split f]
 linarith only[hw,ggQ hp,mul_le_mul_of_nonneg_left hc hρ]
variable{C:Ideal R}{H P:R}{m n A:ℚ}{G:a5j}{s:K}
 {Γ t:Finset K}{h M N:ℕ}{Φ:Phase}{L:List (Ideal R)}
theorem gda.gdu(a:gda C H P m n G s Γ t h Φ L)(hy:0<bbi H)
  (hM:(M:ℚ)=2*m)(hN:(N:ℚ)=2*n)
  (aXv:gdp m n m n≤A∨(gc4 h (M-1) (N-1)∧gc7 m n A)):
  (L.map (due G s Γ)).sum≤residual C H m n A:=by
 have hny:1≤n:=le_trans (by exact_mod_cast hy) a.law.height
 rcases aXv with h|h
 · have hs:=ggQ (c:=fun J=>gdI J m n) (L:=L) (f:=due G s Γ) (p:=1)
    (fun _ hJ=>by rw[one_mul];exact a.ggS hJ hy hM hN)
   rw[one_mul] at hs
   exact(hs.trans (a.capacity hny)).trans
    (by simpa only[one_mul] using a.minimum hny (δ:=1) le_rfl (by simpa using h))
 obtain⟨heps,h⟩:=h
 obtain⟨β,ρ,b,r,first,top,hβ,hρ,hmin,hb,hr,htop,hfirst,hticket,hsteps⟩:=h.data
 have hM':3≤M:=by exact_mod_cast h.ready.trans_eq hM.symm
 have hN':2≤N:=by exact_mod_cast (show(2:ℚ)≤N by linarith only[hny,hN])
 have hNM:N≤M:=by exact_mod_cast (show(N:ℚ)≤M by linarith only[a.law.order,hM,hN])
 have hl:((M-1:ℕ):ℚ)+1=2*m:=by rw[←hM];exact_mod_cast Nat.sub_add_cancel (by omega:1≤M)
 have hw:((N-1:ℕ):ℚ)+1=2*n:=by rw[←hN];exact_mod_cast Nat.sub_add_cancel (by omega:1≤N)
 have guard (v:dZS) (ρ' lo:ℚ) (hv:v.OK m n ρ')
   (hs:gex b r v m n lo 1 1∧gex b r v m n lo n n∧gex b r v m n lo m n):=
  geA hb hr hv hs.1 hs.2.1 hs.2.2
   (show 1≤(bbi H:ℚ) by exact_mod_cast hy)
   (Nat.cast_le.mpr a.law.branch.xy) a.law.width a.law.height a.law.order
 have hcut:=ggM a.law hy a.div
 refine ggO (β:=β) (by linarith only[hβ.1])
  (fun J hJ=>ggN (a.div.has J hJ).2.2.2.le) (a.capacity hny) hcut
  (a.minimum hny hβ.2 hmin) ?_
 intro J hJ he hj K hK htail
 change (∀k∈K,gdJ J+gdJ k≤count m n (bbh H) (bbi H)) at htail
 have pay {ρ' u:ℚ} (ht:ggL m n A ρ' u) (hj':gdJ J≤u):=
  a.ggR hβ.1 hy hl hw (by omega) (by omega) (by omega) heps ht hJ he hj'
 by_cases a4b:gdJ J≤first
 · refine⟨ρ,by linarith only[hρ.1],?_,pay hticket a4b⟩
   have hfirst':=(guard r ρ top hr hfirst).1
   have hbig:=le_of_not_gt fun e=>he.not_ge (a.cropped hJ hy (by linarith only[hβ.1]) hβ.2 hb e)
   intro k hk
   exact a.cropped (hK _ hk) hy hρ.1 hρ.2 hr (by linarith only[htail _ hk,hfirst',hbig])
 have hlimit:=(geB a.law.width a.law.height (by linarith only[hny]) a.law.order).trans htop
 obtain⟨lo,u,ρ',v,hearly,hj',hρ',hv,hs,ht⟩:=
  hsteps.choose (lt_of_not_ge a4b) (hj.trans hlimit)
 refine⟨ρ',by linarith only[hρ'.1],?_,pay ht hj'⟩
 have hshape:=(guard v ρ' lo hv hs).2
 intro k hk
 exact a.cropped (hK _ hk) hy hρ'.1 hρ'.2 hv (by linarith only[htail _ hk,hshape,hearly])
end ahk.Shift
end
end
section
noncomputable section
namespace ahk.Shift
open ahk.Dual
/-- Monotone area bound, with a floor at the initial narrow degree. -/
def gdd(g:ℚ):=max (372/10*max 38 g) (1196/100*(max 38 g)^2+2)
structure gc3(m n A B:ℚ):Prop where
 scalar:2*m*(n+1)+(2*m+1)/4≤A
 axis:2*((n+1)*(2*m-2*n)+(m+1)*(2*n-1))≤A
 jet:2*n-1≤B
def gc2(M N:ℕ):Prop:=
 let m:=(M:ℚ)/2
 let n:ℚ:=N
 let Q:=gdd (Plane.fee θ m n)
 let A:=4*Plane.a θ*Q
 gc3 m n A (gc6.c θ*Q) ∧
  (gdp m n m n≤A∨(gc4 1144 (M-1) (2*N-1)∧gc7 m n A))
def gdc:Prop:=
 ∀M N:ℕ,1≤N→2*N≤M→28896*M+118256*N≤7922160→ gc2 M N
namespace gd7
open gd6
variable{M n k A j u L D T R d:ℕ}{a:ℚ}
/-- The integer normalization is the same as that of `ShiftEnds20`. -/
def gh3(T A D k z L R d:ℕ):Bool:=
 decide (L*L+20*d≤20*D∧(L+2*R)*(L+2*R)≤20*D ∧
  1000*T≤A+1000*d∧1000*T≤A+68*T+246*d ∧
  1000*T+k*z*R≤A+1000*z*R∧1000*T+k*z*R≤A+68*T+932*z*R)
def gh4(M n A k j:ℕ):Bool:=
 let L:=M+4*n-7
 let D:=2*n*(2*(M-n)+1)-2*j
 let R:=(gh5 (20*D)-L)/2
 let d:=D-(L*L+19)/20
 let z:=min (M-2*n) (2*(2*n-1))
 decide (2*j≤2*n*(2*(M-n)+1)) && gh3 (gev M n) A D k z L R d
theorem gh1(h:gh3 T A D k u L R d=true)
  (ha:(A:ℚ)≤1000*a)(hk:k≤932):
  gdx T ((L:ℚ)-5) D ((u:ℚ)/2) R d ((k:ℚ)/1000) (932/1000) (246/1000) ((T:ℚ)-a):=by
 simp only[gh3,decide_eq_true_eq] at h
 obtain⟨h₁,h₂,h₃,h₄,h₅,h₆⟩:=h
 qify at h₁ h₂ h₃ h₄ h₅ h₆ hk
 refine⟨by positivity,by positivity,by positivity,by linarith only[hk],
  by norm_num,by norm_num,by positivity,?_,?_,?_,?_,?_,?_⟩
 · rw[sub_add_cancel,max_eq_left (by positivity)]
   linarith only[h₁]
 · rw[sub_add_cancel,max_eq_left (by positivity)]
   linarith only[h₂]
 · linarith only[h₃,ha]
 · linarith only[h₄,ha]
 · linarith only[h₅,ha]
 · linarith only[h₆,ha]
theorem gh8(hn:1≤n)(hm:2*n≤M)(hg:7≤M+4*n)
  (ha:(A:ℚ)≤1000*a)(hk:k≤932)(h:gh4 M n A k j=true):
  ggL (M/2) n a ((k:ℚ)/1000) j:=by
 simp only[gh4,Bool.and_eq_true,decide_eq_true_eq] at h
 have he:=gh1 h.2 ha hk
 have hl:(↑(M+4*n-7:ℕ):ℚ)-5=2*((M:ℚ)/2)+4*n-12:=by
  rw[Nat.cast_sub hg]
  push_cast
  ring
 have hd:(↑(2*n*(2*(M-n)+1)-2*j:ℕ):ℚ)=shape (M/2) n j:=by
  rw[Nat.cast_sub h.1,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,
   Nat.cast_sub (by omega:n≤M)]
  unfold shape
  push_cast
  ring
 rw[gd6.total hn hm,hl,hd] at he
 refine⟨_,_,_,?_,?_,he⟩
 · have h₁:=min_le_left (M-2*n) (2*(2*n-1))
   have h₂:(↑(min (M-2*n) (2*(2*n-1)):ℕ):ℚ)≤ ↑(M-2*n:ℕ):=by exact_mod_cast h₁
   rw[Nat.cast_sub hm] at h₂
   push_cast at h₂ ⊢
   linarith only[h₂]
 · have h₁:=min_le_right (M-2*n) (2*(2*n-1))
   have h₂:(↑(min (M-2*n) (2*(2*n-1)):ℕ):ℚ)≤ ↑(2*(2*n-1):ℕ):=by exact_mod_cast h₁
   rw[Nat.cast_mul,Nat.cast_sub (by omega:1≤2*n)] at h₂
   push_cast at h₂ ⊢
   linarith only[h₂]
def gh6(M n A β ρ top:ℕ):ℕ→ List (ℕ×ℕ)→Bool
 | lo,[]=>decide (top≤lo)
 | lo,(r,hi)::adu=>
   decide (125≤r∧r≤932) && ghZ M n r (ghY M n r) &&
   fits M n lo (ghY M n β) (ghY M n ρ) (ghY M n r) && gh4 M n A r hi &&
   gh6 M n A β ρ top hi adu
theorem gh7{β ρ top lo:ℕ}{rows:List (ℕ×ℕ)}
  (hn:1≤n)(hm:2*n≤M)(hg:7≤M+4*n)(ha:(A:ℚ)≤1000*a)
  (hb:ghZ M n β (ghY M n β)=true)(hr:ghZ M n ρ (ghY M n ρ)=true)
  (h:gh6 M n A β ρ top lo rows=true):
  ggK ((M:ℚ)/2) n a top (ghY M n β) (ghY M n ρ) lo:=by
 induction rows generalizing lo with
 | nil=>
  simp only[gh6,decide_eq_true_eq] at h
  exact .done (by exact_mod_cast h)
 | cons row rows ih=>
  obtain⟨r,i⟩:=row
  simp only[gh6,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩:=h
  have hp:=cover (by omega:n≤M) (gh0 hb) (gh0 hr) (gh0 h₁) h₂
  refine .more (ρ:=(r:ℚ)/1000) (hi:=(i:ℚ)) ?_ (gh0 h₁) hp
   (gh8 hn hm hg ha h₀.2 h₃) (ih h₄)
  qify at h₀
  constructor<;>linarith only[h₀.1,h₀.2]
def gep(M n A β ρ first:ℕ)(rows:List (ℕ×ℕ)):Bool:=
 let top:=upper M n
 let b:=ghY M n β
 let r:=ghY M n ρ
 decide (3≤M∧700≤β∧β≤1000∧125≤ρ∧ρ≤932 ∧
  β*gev M n≤A∧4*n*(M-n)+2*M≤4*top) &&
 ghZ M n β b && ghZ M n ρ r && fits M n top b r r &&
 gh4 M n A ρ first && gh6 M n A β ρ top first rows
theorem ger{β ρ first:ℕ}{rows:List (ℕ×ℕ)}
  (hn:1≤n)(hm:2*n≤M)(ha:(A:ℚ)≤1000*a)
  (h:gep M n A β ρ first rows=true):gc7 ((M:ℚ)/2) n a:=by
 simp only[gep,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨⟨⟨h₀,hb⟩,hr⟩,hc⟩,ht⟩,hs⟩:=h
 obtain⟨hM,hβ,hβ',hρ,hρ',hfee,htop⟩:=h₀
 have hg:7≤M+4*n:=by omega
 have htop':=gh9 (by omega:n≤M)
 have gh2:=(Nat.cast_le (α:=ℚ)).mpr htop
 rw[htop',Nat.cast_mul] at gh2
 have shape:=cover (by omega:n≤M) (gh0 hb) (gh0 hr) (gh0 hr) hc
 have hpay:=gh8 hn hm hg ha hρ' ht
 have steps:=gh7 hn hm hg ha hb hr hs
 refine⟨?_,(β:ℚ)/1000,(ρ:ℚ)/1000,_,_,_,_,?_,?_,?_,gh0 hb,gh0 hr,?_,shape,hpay,steps⟩
 · qify at hM
   linarith only[hM]
 · qify at hβ hβ'
   constructor<;>linarith only[hβ,hβ']
 · qify at hρ hρ'
   constructor<;>linarith only[hρ,hρ']
 · qify at hfee
   rw[gd6.total hn hm] at hfee
   linarith only[hfee,ha]
 · norm_num only[Nat.cast_ofNat] at gh2
   linarith only[gh2]
end gd7
end ahk.Shift
end
end
