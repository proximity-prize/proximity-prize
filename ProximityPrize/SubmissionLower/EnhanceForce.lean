import ProximityPrize.SubmissionLower.CramerLink
set_option linter.all false
set_option Elab.async false
section
noncomputable section
namespace ahk.Geo.f2k
set_option backward.isDefEq.respectTransparency false
open MvPolynomial baw baw.baA abk.Geometry Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
variable{F:R}{g:a5j}{w₀:K}
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
/-- At jet index one, project the coefficients to the base field. If the
projection is a multiple of the original equation, differentiate along the
physical jets. Its second jet coefficient then certifies nondivisibility. -/
theorem avC(hy:wt (fsP slots) F=1):
  ∃V:R, ¬ F∣V∧wt (fsQ slots) V≤wt (fsQ slots) F ∧
   wt (fsP slots) V≤2 ∧
   (∀j:Fin 2,wt (fsT slots j) V≤wt (fsT slots j) F) ∧
   (∀z:K,MvPolynomial.aeval (point g w₀ z) F=0 →
    MvPolynomial.aeval (point g w₀ z) V=0):=by
 have hw:degreeOf 2 F=0:=by
  apply Nat.eq_zero_of_le_zero
  apply degreeOf_le_iff.mpr
  intro m hm
  have h:m 1+2*m 2≤1:=(Finset.le_sup (f:=fsP slots) hm).trans hy.le
  omega
 have h₁:bbi F=1:=by
  have he:wt (fsP slots) F=bbi F:=by
   apply le_antisymm
   · apply Finset.sup_le
     intro m hm
     change m 1+2*m 2≤degreeOf 1 F
     rw[Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp hw.le m hm)]
     exact degreeOf_le_iff.mp le_rfl m hm
   · apply degreeOf_le_iff.mpr
     intro m hm
     exact(Nat.le_add_right (m 1) (2*m 2)).trans (Finset.le_sup (f:=fsP slots) hm)
  exact he.symm.trans hy
 have hf:F≠0:=by
  intro hz
  rw[hz] at h₁
  simp[bbi] at h₁
 obtain⟨H,l⟩:=Flow.h5o hf
 have hs:baE.Bound H (wt (fsQ slots) F) 1 (fun j=>wt (fsT slots j) F):=by
  apply baE.qse.mpr
  apply(ba9 slots).mpr
  have hi:wt (fsP slots) (bb4 H)≤wt (fsP slots) F:=Finset.sup_mono l.small
  exact⟨Finset.sup_mono l.small,hi.trans hy.le,fun _=>Finset.sup_mono l.small⟩
 by_cases hd:F∣bb4 H
 · obtain⟨_,hn⟩:=l.regular (by omega) (by rw[h₁];decide) hw hd
   have hfree:=(l.fits hw).free
   have hk:=(ba9 slots).mp (baE.qse.mp hs.move)
   refine⟨bb4 (Flow.move H),?_,hk.1,hk.2.1,hk.2.2,?_⟩
   · rintro ⟨Q,hQ⟩
     apply hn
     have hz:pderiv 2 F=0:=pderiv_eq_zero_of_notMem_vars
      (fun h=>mem_vars_iff_degreeOf_ne_zero.mp h hw)
     have he:pderiv 2 (bb4 (Flow.move H))=bb4 (Flow.slope H):=by
      rw[bb4,pderiv_map,baE.qsd hfree]
     rw[←he,hQ]
     simp only[Derivation.leibniz,smul_eq_mul,hz,mul_zero,add_zero,zero_add]
     exact dvd_mul_right _ _
   intro z hz
   rw[h5A,qsf _ _ _ _ hfree,l.zeros g w₀ z hz,mCD,map_zero]
 have hk:=(ba9 slots).mp (baE.qse.mp hs)
 refine⟨bb4 H,hd,hk.1,hk.2.1.trans (by decide),hk.2.2,?_⟩
 intro z hz
 rw[h5A,l.zeros g w₀ z hz,map_zero]
end ahk.Geo.f2k
end
end
section
noncomputable section
namespace ahk.Geo.f2k
set_option backward.isDefEq.respectTransparency false
open baw baw.baA baw.avW abk.Geometry Finset
open MvPolynomial (aeval)
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
variable{F Q V H:R}{i j l G C:ℕ}{t:ℚ}{x:Fin 5→Ω}
variable{N:Net Ω (Fin 5)}{A:Fin 2→ℕ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
def f2m(N:Net Ω (Fin 5))(C:ℕ):Prop:=
 ∃(g:a5j) (w:K) (Γ:Finset K) (G:ℕ) (A:Fin 2→ℕ),2*C≤G ∧
  ∀(i:ℕ) (f:R),f∈N.V i↔f∈ba8 slots Ω 88021 28892 A ∧
   ∀x∈f2w g w Γ,dZ2 (f2t G C) x f i
private theorem aEC(hy:wt (fsP slots) H=1):
  ∃F:R,F∣H∧Prime F∧wt (fsP slots) F=1:=by
 induction H using UniqueFactorizationMonoid.induction_on_prime with
 | h₁=>simp[wt] at hy
 | h₂ c hc=>
  obtain⟨q,hq,rfl⟩:=MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hc
  have hu:=hq.ne_zero
  simp[wt,MvPolynomial.support_C,hu,fsP] at hy
 | h₃ f q hf hq ih=>
  have he:wt (fsP slots) q+wt (fsP slots) f=1:=
   (bcA _ (bcr slots) hq.ne_zero hf).symm.trans hy
  by_cases h:wt (fsP slots) q=1
  · exact⟨q,dvd_mul_right ..,hq,h⟩
  obtain⟨F,hd,hF,hf⟩:=ih (by omega)
  exact⟨F,hd.trans (dvd_mul_left ..),hF,hf⟩
private theorem size_swap{u:(Fin 5 →₀ ℕ)→ℕ}
  (hu:∀a b,u (a+b)=u a+u b)(hl:l≤j)
  (hf:F≠0)(hq:Q≠0)(hv:V≠0)(hd:wt u V≤2*wt u F):
  wt u (F^(j-l)*(Q*V^l))≤wt u (F^(j+l)*Q):=by
 have mul {f g:R} (h:f≠0) (h':g≠0):
   wt u (f*g)=wt u f+wt u g:=bcA _ hu h h'
 rw[mul (pow_ne_zero _ hf) (mul_ne_zero hq (pow_ne_zero _ hv)),
  mul hq (pow_ne_zero _ hv),mul (pow_ne_zero _ hf) hq,
  f2E hu hf,f2E hu hv,f2E hu hf,Nat.add_mul,Nat.sub_mul]
 have hd':=Nat.mul_le_mul_left l hd
 rw[show l*(2*wt u F)=2*(l*wt u F) by ring] at hd'
 have:=Nat.mul_le_mul_right (wt u F) hl
 omega
private theorem f2p(hl:l≤j)
  (hf:F≠0)(hq:Q≠0)(hv:V≠0)(hy:wt (fsP slots) F=1)
  (h₀:wt (fsQ slots) V≤wt (fsQ slots) F)
  (h₁:wt (fsP slots) V≤2)
  (h₂:∀i,wt (fsT slots i) V≤wt (fsT slots i) F)
  (hs:F^(j+l)*Q∈ba8 slots Ω 88021 28892 A):
  F^(j-l)*(Q*V^l)∈ba8 slots Ω 88021 28892 A:=by
 obtain⟨a,b,c⟩:=(ba9 slots).mp hs
 exact(ba9 slots).mpr
  ⟨(size_swap (bcs slots) hl hf hq hv (by omega)).trans a,
   (size_swap (bcr slots) hl hf hq hv (by omega)).trans b,
   fun i=>(size_swap (fy8 slots i) hl hf hq hv
    (by have:=h₂ i;omega)).trans (c i)⟩
private def order(w:Fin 5→ℕ)(x:Fin 5→Ω)(F:R):=f2u w (around x F)
private theorem order_mul(w:Fin 5→ℕ)(x:Fin 5→Ω)
  (hf:F≠0)(hq:Q≠0):order w x (F*Q)= order w x F+order w x Q:=by
 unfold order
 rw[map_mul]
 exact f2v _ ((map_ne_zero_iff _ (f2o x)).mpr hf)
  ((map_ne_zero_iff _ (f2o x)).mpr hq)
private theorem order_pow(w:Fin 5→ℕ)(x:Fin 5→Ω)
  (hf:F≠0)(n:ℕ):order w x (F^n)=n*order w x F:=by
 induction n with
 | zero=>
  rw[pow_zero,Nat.zero_mul]
  have hs:=order_mul w x (one_ne_zero:(1:R)≠0) one_ne_zero
  rw[one_mul] at hs
  omega
 | succ n ih=>
  rw[pow_succ,order_mul w x (pow_ne_zero _ hf) hf,ih,Nat.succ_mul]
private theorem f2D(hg:2*C≤G)(d:Fin 5 →₀ ℕ):
  d=0∨Finsupp.weight (f2t G C) d=C ∨
   2*C≤Finsupp.weight (f2t G C) d:=by
 rw[f2C]
 rcases Nat.eq_zero_or_pos (f2r d) with h|h
 · rw[h,mul_zero,zero_add]
   rcases Nat.eq_zero_or_pos (tailSize d) with u|u
   · left
     unfold f2r at h
     unfold tailSize at u
     ext k
     fin_cases k<;>simp<;>omega
   by_cases h₁:tailSize d=1
   · exact Or.inr (Or.inl (by rw[h₁,mul_one]))
   exact Or.inr (Or.inr (by rw[mul_comm 2];exact Nat.mul_le_mul_left _ (by omega)))
 exact Or.inr (Or.inr (hg.trans ((Nat.le_mul_of_pos_right _ h).trans (Nat.le_add_right _ _))))
private theorem f2z(hg:2*C≤G)(hf:F≠0)
  (hp:0<order (f2t G C) x F):
  order (f2t G C) x F=C∨2*C≤order (f2t G C) x F:=by
 have hn:=(map_ne_zero_iff _ (f2o x)).mpr hf
 obtain⟨d,_,he⟩:=Finset.exists_mem_eq_inf'
  (MvPolynomial.support_nonempty.mpr hn) (Finsupp.weight (f2t G C))
 unfold order f2u at hp ⊢
 rw[dite_eq_left hn,he] at hp ⊢
 exact(f2D hg d).resolve_left (by rintro rfl;simp at hp)
private theorem f2y(hg:2*C≤G)(hf:F≠0)(hv:V≠0)
  (he:aeval x F=0→aeval x V=0)
  (hp:0<order (f2t G C) x F):
  C≤order (f2t G C) x V:=by
 have h:dZ2 (f2t G C) x F 1:=(dZ2.f2s hf).mpr hp
 have hz:=he (h.acv (by decide))
 apply(dZ2.f2s hv).mp
 intro d hd
 rcases f2D hg d with e|e|e
 · subst d
   exact False.elim ((MvPolynomial.mem_support_iff.mp hd) ((f2n _ _).trans hz))
 · exact e.ge
 omega
private theorem f2A(hl:l≤j)(hg:2*C≤G)
  (hf:F≠0)(hq:Q≠0)(hv:V≠0)
  (he:aeval x F=0→aeval x V=0)
  (hs:dZ2 (f2t G C) x (F^(j+l)*Q) i):
  dZ2 (f2t G C) x (F^(j-l)*(Q*V^l)) (min (i-l*C) ((j+(j-l))*C)):=by
 let w:=f2t G C
 have h:i≤order w x (F^(j+l)*Q):=
  (dZ2.f2s (mul_ne_zero (pow_ne_zero _ hf) hq)).mp hs
 apply(dZ2.f2s (mul_ne_zero (pow_ne_zero _ hf) (mul_ne_zero hq (pow_ne_zero _ hv)))).mpr
 change _≤order w x (F^(j-l)*(Q*V^l))
 rw[order_mul _ _ (pow_ne_zero _ hf) hq,order_pow _ _ hf] at h
 rw[order_mul _ _ (pow_ne_zero _ hf) (mul_ne_zero hq (pow_ne_zero _ hv)),
  order_mul _ _ hq (pow_ne_zero _ hv),order_pow _ _ hf,order_pow _ _ hv]
 by_cases h₀:order w x F=0
 · rw[h₀,mul_zero] at h ⊢
   omega
 have hV:C≤order w x V:=f2y hg hf hv he (Nat.pos_of_ne_zero h₀)
 have hlV:=Nat.mul_le_mul_left l hV
 have hlC:=Nat.mul_le_mul_right C hl
 rcases f2z (x:=x) hg hf (Nat.pos_of_ne_zero h₀) with e|e
 · change order w x F=C at e
   rw[e,Nat.add_mul] at h
   rw[e,Nat.sub_mul]
   omega
 have hlF:(j-l)*(2*C)≤(j-l)*order w x F:=Nat.mul_le_mul_left _ e
 rw[show(j-l)*(2*C)=2*((j-l)*C) by ring,Nat.sub_mul] at hlF
 rw[Nat.add_mul,Nat.sub_mul]
 omega
private theorem f2q(hl:l≤j)(ht:t<(j:ℚ)*C)
  (hi:t+(j:ℚ)*C< i):
  t+((j-l:ℕ):ℚ)*C < ↑(min (i-l*C) ((j+(j-l))*C):ℕ):=by
 rw[Nat.cast_min]
 apply lt_min
 · have hc:(i:ℚ)-l*C≤ ↑(i-l*C:ℕ):=by
    rw[sub_le_iff_le_add]
    exact_mod_cast (show i≤ i-l*C+l*C by omega)
   rw[Nat.cast_sub hl]
   exact lt_of_lt_of_le (by linarith only[hi]) hc
 push_cast
 linarith only[ht]
private theorem f2m.step(pr:f2m N C)(hf:f2l N t C H)
  (hp:Prime F)(hd:F∣H)(hy:wt (fsP slots) F=1)
  (hl:l≤j)(ht:t<(j:ℚ)*C)(hi:i≤N.T)(hu:t+(j:ℚ)*C< i)
  (hq:F^(j+l)*Q∈N.V i):F∣Q:=by
 by_cases hn:Q=0
 · rw[hn];exact dvd_zero _
 obtain⟨g,w,Γ,G,A,hg,ha⟩:=pr
 obtain⟨V,hv,h₀,h₁,h₂,he⟩:=avC (g:=g) (w₀:=w) hy
 have hz:V≠0:=fun h=>hv (h.symm ▸ dvd_zero _)
 let d:=min (i-l*C) ((j+(j-l))*C)
 have hle:d≤N.T:=le_trans (min_le_left ..) ((Nat.sub_le _ _).trans hi)
 have hp':=(ha _ _).mp hq
 have hm:F^(j-l)*(Q*V^l)∈N.V d:=by
  apply(ha _ _).mpr
  refine⟨f2p hl hp.ne_zero hn hz hy h₀ h₁ h₂ hp'.1,?_⟩
  rintro x ⟨v,hv',rfl⟩
  exact f2A hl hg hp.ne_zero hn hz (he v) (hp'.2 _ ⟨v,hv',rfl⟩)
 have hd':=(pow_dvd_pow_of_dvd hd _).trans
  (hf.2 _ hle _ (f2q hl ht hu) _ hm)
 rw[pow_succ] at hd'
 have hdiv:F∣Q*V^l:=
  (mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)).mp hd'
 exact(hp.dvd_or_dvd hdiv).resolve_right (fun h=>hv (hp.dvd_of_dvd_pow h))
private theorem f2m.more(pr:f2m N C)(hf:f2l N t C H)
  (hp:Prime F)(hd:F∣H)(hy:wt (fsP slots) F=1)
  (ht:t<(j:ℚ)*C)(hi:i≤N.T)(hu:t+(j:ℚ)*C< i)
  {f:R}(hq:f∈N.V i)(r:ℕ)(hr:r≤j):
  F^(j+r+1)∣f:=by
 induction r with
 | zero=>exact(pow_dvd_pow_of_dvd hd _).trans (hf.2 i hi j hu f hq)
 | succ r ih=>
  have hv:F^(j+(r+1))∣f:=by rw[←add_assoc];exact ih (by omega)
  obtain⟨Q,rfl⟩:=hv
  have hb:=pr.step hf hp hd hy hr ht hi hu hq
  rw[pow_succ]
  exact mul_dvd_mul_left _ hb
private theorem f2B(hy:wt (fsP slots) F=1):
  1≤wt (fsQ slots) F:=by
 by_contra h
 have hz:wt (fsP slots) F≤0:=by
  apply Finset.sup_le
  intro d hd
  have hu:fsQ slots d≤0:=(Finset.le_sup (f:=fsQ slots) hd).trans (show wt (fsQ slots) F≤0 by omega)
  unfold fsQ at hu
  unfold fsP
  omega
 omega
/-- When the index of the common divisor is one, an additional first-order
factor can be forced repeatedly above the second copy of the gate. -/
theorem f2m.av2(pr:f2m N C)(hf:f2l N t C H)
  (hy:wt (fsP slots) H=1)(hr:l≤j)
  (ht:0<l→t<(j:ℚ)*C)(hi:i≤N.T)(hu:t+(j:ℚ)*C< i):
  ∃W:R,W≠0∧(∀f∈N.V i,W∣f) ∧
   (j+1)*wt (fsQ slots) H+l≤wt (fsQ slots) W ∧
   (j+1)*wt (fsP slots) H+l≤wt (fsP slots) W ∧
   ∀a,(j+1)*wt (fsT slots a) H≤wt (fsT slots a) W:=by
 obtain⟨F,hd,hp,hy'⟩:=aEC hy
 refine⟨H^(j+1)*F^l,mul_ne_zero (pow_ne_zero _ hf.1) (pow_ne_zero _ hp.ne_zero),?_,?_,?_,?_⟩
 · intro f h
   have hdiv:=hf.2 _ hi _ hu _ h
   rcases Nat.eq_zero_or_pos l with e|hpos
   · rw[e,pow_zero,mul_one];exact hdiv
   have hm:=pr.more hf hp hd hy' (ht hpos) hi hu h l hr
   obtain⟨S,hS⟩:=hd
   have hs:S≠0:=by rintro rfl;exact hf.1 (by rw[hS,mul_zero])
   have hrp:IsRelPrime F S:=by
    apply hp.irreducible.isRelPrime_iff_not_dvd.mpr
    rintro ⟨T,hT⟩
    have hT':T≠0:=by rintro rfl;exact hs (by rw[hT,mul_zero])
    have h₁:wt (fsP slots) H=wt (fsP slots) F+wt (fsP slots) S:=by
     rw[hS];exact bcA _ (bcr slots) hp.ne_zero hs
    have h₂:wt (fsP slots) S=wt (fsP slots) F+wt (fsP slots) T:=by
     rw[hT];exact bcA _ (bcr slots) hp.ne_zero hT'
    omega
   have hp':F^(j+l+1)*S^(j+1)∣f:=
    (IsRelPrime.pow hrp).mul_dvd hm ((pow_dvd_pow_of_dvd (show S∣H by
     rw[hS];exact dvd_mul_left ..) _).trans hdiv)
   rw[hS,mul_pow,show F^(j+1)*S^(j+1)*F^l=F^(j+l+1)*S^(j+1) by
    rw[show j+l+1=j+1+l by omega,pow_add];ring]
   exact hp'
 · have hw:wt (fsQ slots) (H^(j+1)*F^l) =
     wt (fsQ slots) (H^(j+1))+wt (fsQ slots) (F^l):=
    bcA _ (bcs slots) (pow_ne_zero _ hf.1) (pow_ne_zero _ hp.ne_zero)
   rw[hw,f2E (bcs slots) hf.1,f2E (bcs slots) hp.ne_zero]
   exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (f2B hy')) _
 · have hw:wt (fsP slots) (H^(j+1)*F^l) =
     wt (fsP slots) (H^(j+1))+wt (fsP slots) (F^l):=
    bcA _ (bcr slots) (pow_ne_zero _ hf.1) (pow_ne_zero _ hp.ne_zero)
   rw[hw,f2E (bcr slots) hf.1,f2E (bcr slots) hp.ne_zero,hy',mul_one]
 · intro a
   have hw:wt (fsT slots a) (H^(j+1)*F^l) =
     wt (fsT slots a) (H^(j+1))+wt (fsT slots a) (F^l):=
    bcA _ (fy8 slots a) (pow_ne_zero _ hf.1) (pow_ne_zero _ hp.ne_zero)
   rw[hw,f2E (fy8 slots a) hf.1]
   exact Nat.le_add_right _ _
end ahk.Geo.f2k
end
end
