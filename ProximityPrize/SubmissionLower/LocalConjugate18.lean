import ProximityPrize.SubmissionLower.Arc029
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
/-! Transport a differential equation through a coefficient automorphism preserving its law. -/
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace aaa.Plane
open MvPolynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
/-- Two fraction presentations with the same kernel give a field isomorphism. -/
private theorem dTt{R F:Type} [CommRing R][Field F]
  {f g:R →+* F}(hf:Fractions f)(hg:Fractions g)
  (hk:∀a,f a=0↔g a=0):
  ∃θ:F ≃+* F, ∀a,θ (f a)=g a:=by
 choose a b hb ha using hf
 have hb' (x:F):g (b x)≠0:=fun h=>hb x ((hk _).mpr h)
 let T (x:F):=g (a x)/g (b x)
 have eval (x:F):T x*g (b x)=g (a x):=div_mul_cancel₀ _ (hb' x)
 have spec (x:F) (p q:R) (he:f p=x*f q):T x*g q=g p:=by
  have h₀:f (p*b x-a x*q)=0:=by
   rw[map_sub,map_mul,map_mul,he,ha]
   ring
  have h:=(hk _).mp h₀
  rw[map_sub,map_mul,map_mul,sub_eq_zero] at h
  apply mul_right_cancel₀ (hb' x)
  rw[h,mul_right_comm (T x),eval]
 have him (p:R):T (f p)=g p:=by
  simpa only[map_one,mul_one] using spec (f p) p 1 (by simp)
 have hprod (x y:F):g (b x*b y)≠0:=by
  rw[map_mul]
  exact mul_ne_zero (hb' x) (hb' y)
 let t:F →+* F:={
  toFun:=T
  map_zero':=by simpa only[map_zero] using him 0
  map_one':=by simpa only[map_one] using him 1
  map_add':=by
   intro x y
   apply mul_right_cancel₀ (hprod x y)
   rw[spec (x+y) (a x*b y+a y*b x) (b x*b y) (by
    simp only[map_add,map_mul,ha];ring)]
   simp only[map_add,map_mul,←eval]
   ring
  map_mul':=by
   intro x y
   apply mul_right_cancel₀ (hprod x y)
   rw[spec (x*y) (a x*a y) (b x*b y) (by
    simp only[map_mul,ha];ring)]
   simp only[map_mul,←eval]
   ring }
 have hsur:Function.Surjective t:=by
  intro x
  obtain⟨p,q,hq,he⟩:=hg x
  refine⟨f p/f q,?_⟩
  rw[map_div₀]
  change T (f p)/T (f q)=x
  rw[him,him,he,mul_div_cancel_right₀ _ hq]
 exact⟨RingEquiv.ofBijective t ⟨t.injective,hsur⟩,him⟩
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {σ:E ≃+* E}{θ:Φ ≃+* Φ}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
theorem dTp(hp:aab.principal φ H)(hφ:Fractions φ.toRingHom)
  (σ:E ≃+* E)(hs:Associated (MvPolynomial.map σ.toRingHom H) H):
  ∃θ:Φ ≃+* Φ, ∀P,θ (φ P)=φ (MvPolynomial.map σ.toRingHom P):=by
 let τ:=MvPolynomial.mapEquiv Coord σ
 refine dTt (g:=φ.toRingHom.comp τ.toRingHom) hφ ?_ ?_
 · intro x
   obtain⟨p,q,hq,he⟩:=hφ x
   refine⟨τ.symm p,τ.symm q,?_,?_⟩
   · change φ (τ (τ.symm q))≠0
     rw[τ.apply_symm_apply]
     exact hq
   change φ (τ (τ.symm p))=x*φ (τ (τ.symm q))
   rw[τ.apply_symm_apply,τ.apply_symm_apply]
   exact he
 intro P
 change φ P=0↔φ (MvPolynomial.map σ.toRingHom P)=0
 rw[hp,hp]
 exact(map_dvd_iff (a:=H) (b:=P) τ).symm.trans hs.dvd_iff_dvd_left
private theorem dTs(hc:∀e,d₀ (σ e)=σ (d₀ e))(P:MvPolynomial Coord E):
  dr d₀ 1 (after 3) (MvPolynomial.map σ.toRingHom P) =
   MvPolynomial.map σ.toRingHom (dr d₀ 1 (after 3) P):=by
 have ha (i:Coord):
   MvPolynomial.map σ.toRingHom (after 3 i:MvPolynomial Coord E)=after 3 i:=by
  unfold after
  split<;>simp
 have hd:aaa.shift d₀ (MvPolynomial.map σ.toRingHom P) =
   MvPolynomial.map σ.toRingHom (aaa.shift d₀ P):=by
  ext i
  rw[shift_coeff,coeff_map,coeff_map,shift_coeff]
  exact hc _
 simp only[aeJ,map_add,map_mul,map_one,map_sum,pderiv_map,ha,hd]
/-- The unit relating the two equations rescales the derivation.
Leibniz terms involving its derivative vanish on the hypersurface. -/
private theorem dTr(hp:aab.principal φ H)
  (hs:Associated (MvPolynomial.map σ.toRingHom H) H)
  (hθ:∀P,θ (φ P)=φ (MvPolynomial.map σ.toRingHom P))
  (hd:aaf.aeO φ H d₀ δ)(hc:∀e,d₀ (σ e)=σ (d₀ e)):
  ∃c:Φ, ∀P,δ (θ (φ P))=θ (δ (φ P))*c:=by
 have hh:φ (MvPolynomial.map σ.toRingHom H)=0:=by
  rw[←hθ,(hp H).mpr (dvd_refl _),map_zero]
 obtain⟨u,hu⟩:=hs
 let c:=φ (u:MvPolynomial Coord E)
 have hscale (D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)):
   φ (D H)=φ (D (MvPolynomial.map σ.toRingHom H))*c:=by
  conv_lhs=>rw[←hu,D.leibniz,smul_eq_mul,smul_eq_mul]
  rw[map_add,map_mul,map_mul,hh,zero_mul,zero_add,mul_comm]
 have hp':=hscale ((pderiv (R:=E) 3).restrictScalars ℤ)
 change φ (pderiv 3 H)=φ (pderiv 3 (MvPolynomial.map σ.toRingHom H))*c at hp'
 rw[pderiv_map] at hp'
 have hd':=hscale (dr d₀ 1 (after 3))
 rw[dTs hc] at hd'
 refine⟨c,fun P=> ?_⟩
 rw[hθ,hd,hd,hθ]
 simp only[aaf.shift,Implicit.agb,map_sub,map_mul,dTs hc,pderiv_map,hp',hd']
 ring
theorem dTq(hp:aab.principal φ H)(hφ:Fractions φ.toRingHom)
  (hs:Associated (MvPolynomial.map σ.toRingHom H) H)
  (hθ:∀P,θ (φ P)=φ (MvPolynomial.map σ.toRingHom P))
  (hd:aaf.aeO φ H d₀ δ)(hc:∀e,d₀ (σ e)=σ (d₀ e)):
  ∀z,δ z=0→δ (θ z)=0:=by
 obtain⟨c,hc'⟩:=dTr hp hs hθ hd hc
 intro z hz
 obtain⟨a,b,hb,he⟩:=hφ z
 change φ a=z*φ b at he
 change φ b≠0 at hb
 have hD:=congrArg δ he
 rw[δ.leibniz,smul_eq_mul,smul_eq_mul,hz,mul_zero,add_zero] at hD
 have hT:=congrArg δ (congrArg θ he)
 rw[map_mul θ,δ.leibniz,smul_eq_mul,smul_eq_mul,hc',hc',hD,map_mul] at hT
 apply mul_left_cancel₀ ((map_ne_zero_iff θ θ.injective).mpr hb)
 rw[mul_zero]
 linear_combination -hT
end aaa.Plane
end
end
section
/-! A coefficient automorphism fixing a sample preserves its local order. -/
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace aaa.Plane
open MvPolynomial abk.Geometry
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}{v:Gauge.abn Φ}
 {σ:E ≃+* E}{θ:Φ ≃+* Φ}
/-- Both ideals defining proximity are invariant. For the sample ideal it suffices
to check ordinary evaluation and then take powers. -/
private theorem m6X
  (hθ:∀P,θ (φ P)=φ (MvPolynomial.map σ.toRingHom P))
  (hu:∀i,σ (u i)=u i)(P:MvPolynomial Coord E)(n:ℕ):
  ajV φ.toRingHom u n (MvPolynomial.map σ.toRingHom P)↔ajV φ.toRingHom u n P:=by
 let T:=MvPolynomial.map (σ:=Coord) σ.toRingHom
 have hT:Function.Bijective T:=(MvPolynomial.mapEquiv Coord σ).bijective
 have hk:Ideal.comap T (RingHom.ker φ.toRingHom)=RingHom.ker φ.toRingHom:=by
  ext Q
  rw[Ideal.mem_comap,RingHom.mem_ker,RingHom.mem_ker]
  change φ (MvPolynomial.map σ.toRingHom Q)=0↔φ Q=0
  rw[←hθ,map_eq_zero_iff θ θ.injective]
 have ht:Ideal.comap T (afE u 1)=afE u 1:=by
  ext Q
  have he:=MvPolynomial.map_eval σ.toRingHom u Q
  rw[show σ.toRingHom ∘ u=u from funext hu] at he
  rw[Ideal.mem_comap,afF,afF,aeval_eq_eval]
  change MvPolynomial.eval u (MvPolynomial.map σ.toRingHom Q)=0↔_
  rw[←he,map_eq_zero_iff σ.toRingHom σ.injective]
 have hk':=Ideal.map_comap_of_surjective T hT.2 (RingHom.ker φ.toRingHom)
 have ht':=Ideal.map_comap_of_surjective T hT.2 (afE u 1)
 rw[hk] at hk'
 rw[ht] at ht'
 have hn:Ideal.map T (afE u n)=afE u n:=by
  rw[anC u n,Ideal.map_pow,ht']
 have he:=Ideal.comap_map_of_bijective T hT (I:=RingHom.ker φ.toRingHom⊔afE u n)
 rw[Ideal.map_sup,hk',hn] at he
 change P∈Ideal.comap T (RingHom.ker φ.toRingHom⊔afE u n)↔_
 rw[he,ajV]
theorem m6W(hφ:Fractions φ.toRingHom)
  (hθ:∀P,θ (φ P)=φ (MvPolynomial.map σ.toRingHom P))
  (hv:Gauge.Local v φ.toRingHom u)(hu:∀i,σ (u i)=u i):
  ∀x,v.val (θ x)=v.val x:=by
 have hpoly (P:MvPolynomial Coord E):v.val (θ (φ P))=v.val (φ P):=by
  by_cases hp:φ P=0
  · rw[hp,map_zero]
  have hq:φ (MvPolynomial.map σ.toRingHom P)≠0:=by
   rw[←hθ]
   exact(map_ne_zero_iff θ θ.injective).mpr hp
  obtain⟨m,hm,hm'⟩:=hv.order (P:=P) hp
  obtain⟨n,hn,hn'⟩:=hv.order (P:=MvPolynomial.map σ.toRingHom P) hq
  rw[hθ]
  exact le_antisymm
   (hn.le.trans (hv.aN4.mpr ((m6X hθ hu P n).mp hn') hp))
   (hm.le.trans (hv.aN4.mpr ((m6X hθ hu P m).mpr hm') hq))
 intro x
 by_cases hx:x=0
 · rw[hx,map_zero]
 obtain⟨P,Q,hQ,he⟩:=hφ x
 change φ P=x*φ Q at he
 change φ Q≠0 at hQ
 have hp:=hpoly P
 rw[he,map_mul,v.times _ _ ((map_ne_zero_iff θ θ.injective).mpr hx)
  ((map_ne_zero_iff θ θ.injective).mpr hQ),hpoly Q,v.times _ _ hx hQ] at hp
 exact add_right_cancel hp
end aaa.Plane
end
end
