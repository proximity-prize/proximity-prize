import ProximityPrize.SubmissionLower.Thin18
import ProximityPrize.SubmissionLower.Avoid18
import ProximityPrize.SubmissionLower.LocalConjugate18
import ProximityPrize.SubmissionLower.ElimLift18
import Mathlib.Algebra.Polynomial.OfFn
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane
open aaf Gauge abm MvPolynomial abk.Geometry abk.agR Finset
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H P Q:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ D:Derivation ℤ Φ Φ}
 {x y z:Φ}{c n m:ℕ}{b:Bool}
namespace a6s
open Module
variable{t a k l w:ℕ}{w₁:Coord→ℕ}{f h:Polynomial Φ}
local notation "K₂" => base φ 2
local notation "ι" => algebraMap E Φ
variable{σ:E ≃+* E}{θ:Φ ≃+* Φ}{u:Coord→E}{v:abn Φ}{μ:ℚ}
structure a6M(φ:MvPolynomial Coord E →ₐ[E] Φ) (δ:Derivation ℤ Φ Φ)
  (σ:E ≃+* E)(θ:Φ ≃+* Φ):Prop where
 auA:∀P,θ (φ P)=φ (MvPolynomial.map σ.toRingHom P)
 fixed:∀z,δ z=0→δ (θ z)=0
theorem a6M.scalar(T:a6M φ δ σ θ)(a:E):θ (ι a)=ι (σ a):=by
 rw[←φ.commutes]
 change θ (φ (C a))=_
 rw[T.auA,map_C]
 exact φ.commutes _
theorem a6M.gUL(T:a6M φ δ σ θ)(hr:aOL φ w₁ x m t):
  aOL φ w₁ (θ x) m t:=by
 obtain⟨r,hr⟩:=hr
 refine⟨r,fun j=> ?_⟩
 obtain⟨d,hd,h⟩:=hr j
 refine⟨θ d,(map_ne_zero_iff θ θ.injective).mpr hd,fun i hi=> ?_⟩
 obtain⟨P,ha,hb,he⟩:=h i hi
 exact⟨_,ha.auA σ.toRingHom,hb.auA σ.toRingHom,by rw[←T.auA,he,map_mul,map_pow]⟩
theorem a6M.narrow(T:a6M φ δ σ θ)(hx:atF φ δ m a t x):
  atF φ δ m a t (θ x):=
 ⟨T.fixed _ hx.fixed,T.gUL hx.total,T.gUL hx.width⟩
theorem vka(T:a6M φ δ σ θ)(ht:Transcendental E x)(e:E):
  θ x≠ι e:=by
 intro he
 have hx:x=ι (σ.symm e):=θ.injective (by rw[T.scalar,σ.apply_symm_apply,he])
 apply ht
 rw[hx]
 exact isIntegral_algebraMap.isAlgebraic
theorem vj9[CharP Φ 2130706433](F:Frame φ H d₀ δ m a t)
  (T:a6M φ δ σ θ)(hx:atF φ δ m a t x)(ht:Transcendental K₂ x):
  ∃a b c d:E,θ x*(ι c*x+ι d)=ι a*x+ι b∧a*d-b*c≠0:=by
 have ht':=ht.restrictScalars (algebraMap E K₂).injective
 have hc:=vka T ht'
 have hy:=T.narrow hx
 rcases F.j99 hx ht hy with hv|⟨e,he⟩
 case inr=>exact(hc e he).elim
 obtain⟨a,b,c,d,he,hne⟩:=abU ht' (F.aOk hx ht hy) hv
 refine⟨a,b,c,d,he,fun h=> ?_⟩
 have he':ι a*ι d=ι b*ι c:=by rw[←map_mul,←map_mul,sub_eq_zero.mp h]
 by_cases hz:c=0
 · subst c
   rw[map_zero,zero_mul,zero_add] at he hne
   rw[map_zero,mul_zero] at he'
   rw[(mul_eq_zero.mp he').resolve_right hne,zero_mul,zero_add] at he
   exact hc (b/d) (by rw[map_div₀,eq_div_iff hne];exact he)
 have hz':=(map_ne_zero_iff ι (algebraMap E Φ).injective).mpr hz
 apply hc (a/c)
 rw[map_div₀,eq_div_iff hz']
 apply mul_right_cancel₀ hne
 linear_combination ι c*he-he'
theorem vj7{a b c d:E}(ht:Transcendental E x)
  (h:ι a*x+ι b=ι c*x+ι d):a=c∧b=d:=by
 have he:a=c:=by
  by_contra hn
  have hh:ι (a-c)≠0:=(map_ne_zero_iff ι (algebraMap E Φ).injective).mpr (sub_ne_zero.mpr hn)
  have hs:x=ι ((d-b)/(a-c)):=by
   rw[map_div₀,eq_div_iff hh,map_sub,map_sub]
   linear_combination h
  apply ht
  rw[hs]
  exact isIntegral_algebraMap.isAlgebraic
 rw[he] at h
 exact⟨he,(algebraMap E Φ).injective (add_left_cancel h)⟩
theorem vj6(ht:Transcendental E x)(hmon:f.Monic)
  (hi:∃i,f.coeff i=x)(hf:∀i,∃a b:E,f.coeff i=ι a*x+ι b):
  ∃A B:Polynomial E,A.natDegree≤f.natDegree∧B.natDegree≤f.natDegree ∧
    (∃i,A.coeff i=1∧B.coeff i=0)∧A.coeff f.natDegree=0 ∧
    B.coeff f.natDegree=1∧ ∀i,f.coeff i=ι (A.coeff i)*x+ι (B.coeff i):=by
 choose a b h using hf
 let n:=f.natDegree+1
 let A:=Polynomial.ofFn n (fun i=>a i)
 let B:=Polynomial.ofFn n (fun i=>b i)
 have eq (i:ℕ):f.coeff i=ι (A.coeff i)*x+ι (B.coeff i):=by
  unfold A B
  by_cases hn:i<n
  · rw[Polynomial.ofFn_coeff_eq_val_of_lt _ hn,Polynomial.ofFn_coeff_eq_val_of_lt _ hn]
    exact h i
  rw[Polynomial.ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hn),
   Polynomial.ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hn),map_zero,zero_mul,zero_add]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (le_of_not_gt hn)
 obtain⟨i,hi⟩:=hi
 have hm:=vj7 (a:=A.coeff f.natDegree) (b:=B.coeff f.natDegree) (c:=0) (d:=1)
  ht (by rw[←eq,map_zero,map_one,zero_mul,zero_add];exact hmon)
 have hn:1≤n:=by unfold n;omega
 refine⟨A,B,Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt hn _),
  Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt hn _),⟨i,vj7 ht ?_⟩,hm.1,hm.2,eq⟩
 rw[←eq,hi,map_one,one_mul,map_zero,add_zero]
variable[CharP Φ 2130706433]
def vj5(φ:MvPolynomial Coord E →ₐ[E] Φ)(σ:E ≃+* E)
  (f:Polynomial Φ)(z:E):Prop:=
 σ z=z^2130706433→ ∀v:abn Φ, ∀u:Coord→E,Gauge.Local v φ.toRingHom u →
  (∀i,σ (u i)=u i)→ ∀μ:ℚ,0<μ→f.eval (ι z)≠0→lift v μ (ι z) f≤0
theorem a6M.vj8(T:a6M φ δ σ θ)
  (F:Frame φ H d₀ δ (agW h f) a t)(hh:h≠0)
  (hr:h∈aab.afq φ l a w (t+1))(hf:f∈parts h)
  (he:ab0 δ f=0)(hn:h.natDegree<2130706433):
  ∃W:Polynomial E,W≠0∧W.natDegree≤(2130706433+1)*f.natDegree ∧
   ∀z:E,W.eval z≠0→vj5 φ σ f z:=by
 have fx (i:ℕ):δ (f.coeff i)=0:=by
  rw[←ab2,he,Polynomial.coeff_zero]
 have hx (i:ℕ):atF φ δ (agW h f) a t (f.coeff i):=
  u8M F.hφ hh hf hr (aMB E f i) (fx i)
 by_cases hc:∀i,IsAlgebraic K₂ (f.coeff i)
 · refine⟨1,one_ne_zero,by simp,fun z _ _ v u hv _ μ hμ hz=> ?_⟩
   exact hv.aOa isIntegral_algebraMap.isAlgebraic hμ (good hh hf).2.1.ne_zero hz
    (fun i=>agV F.hp F.hφ F.hn F.hd F.hv (hx i).total F.hm F.ht (hc i) (fx i))
 obtain⟨i,hi⟩:=not_forall.mp hc
 have ht:Transcendental K₂ (f.coeff i):=hi
 have ht':=ht.restrictScalars (algebraMap E K₂).injective
 have hmon:=(good hh hf).2.1
 obtain⟨A,B,hA,hB,hAB,hAn,hBn,hff⟩:=vj6 ht' hmon ⟨i,rfl⟩
  (fun j=>F.line (hx i) ht (hx j) (u8M F.hφ hh hf hr
   (add_mem (aMB E f i) (aMB E f j)) (by rw[map_add,fx,fx,add_zero])))
 obtain⟨a,b,c,d,hm,hd⟩:=vj9 F T (hx i) ht
 have he:=f2f σ.toRingHom ((a6r hf).trans_lt hn) hA hB hAB hAn hBn hd
 refine⟨_,he.1,he.2,fun z hw hz v u hv hu μ hμ _=> ?_⟩
 exact f2i hv σ θ T.scalar (m6W F.hφ T.auA hv hu) z hz hμ hmon
  A B _ ht'.ne_zero hff ⟨i,rfl⟩ a b c d hm hw
theorem a6M.guard(T:a6M φ δ σ θ)
  (hp:aab.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(hd:aeO φ H d₀ δ)(hdg:3≤H.degreeOf 3)
  (hv:H.totalDegree<2130706433)(ht:H.totalDegree*a<2130706433)(ha:0<a)
  (hc:100*H.totalDegree*a*a<2130706433*(k+1)*(k+1))
  (hu:aab.width H*t<12*(k+1))(hh:h≠0)
  (hr:h∈aab.afq φ l a w (t+1))(hl:l<2130706433):
  ∃W:Polynomial E,W≠0∧W.natDegree*(k+1)≤(2130706433+1)*h.natDegree ∧
   ∀z:E,W.eval z≠0→ ∀f∈parts h,ab0 δ f=0→k<agW h f→vj5 φ σ f z:=by
 refine a6q hh (vj5 φ σ) fun f hf he hk=>T.vj8 (d₀:=d₀) (H:=H)
  ⟨hp,hφ,hn,hd,hdg,hv,ht,agX hf,ha,?_,?_⟩ hh hr hf he ?_
 · exact hc.trans_le (Nat.mul_le_mul (Nat.mul_le_mul_left _ hk) hk)
 · exact hu.trans_le (Nat.mul_le_mul_left _ hk)
 exact(aab.ag5.mp hr).1.trans_lt hl
end a6s
end aaa.Plane
end
