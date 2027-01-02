import ProximityPrize.SubmissionLower.SectionSlice
import ProximityPrize.SubmissionLower.TwoPane7112
import ProximityPrize.SubmissionLower.SectionChoice
import ProximityPrize.SubmissionLower.SectionScaleBox
import ProximityPrize.SubmissionLower.CardRank
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4700000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 160000
section
noncomputable section
namespace baw.baA
open Finset MvPolynomial Module a6D.Sections
open scoped Classical
variable{σ τ ι κ ν K:Type} [Field K]
variable{E:(Fin 3 ⊕ ι) ≃ σ}{F:(Fin 3 ⊕ κ) ≃ τ}{e:(τ ⊕ ν) ≃ σ}
variable{j:(κ ⊕ ν) ≃ ι}{A:ι→ℕ}{D w:ℕ}
variable{V:Submodule K (MvPolynomial σ K)}
theorem tTy(j:σ)(c r:K)(d:σ →₀ ℕ):
  axis j c (monomial d r)=c^(d j)•monomial (d.erase j) r:=by
 have he:d=d.erase j+Finsupp.single j (d j):=by
  ext k
  by_cases hk:k=j
  · subst k;simp
  simp[Finsupp.erase_ne hk,hk]
 have hf:axis j c (monomial (d.erase j) r)=monomial (d.erase j) r:=by
  rw[axis,aeval_monomial,monomial_eq,algebraMap_eq]
  congr 1
  refine Finsupp.prod_congr (fun k hk=> ?_)
  have hn:k≠j:=by
   rintro rfl
   exact Finsupp.mem_support_iff.mp hk Finsupp.erase_same
  rw[if_neg hn]
 conv_lhs=>rw[he,monomial_add_single,map_mul,hf,map_pow,axis,aeval_X,if_pos rfl]
 rw[mul_comm,←map_pow,C_mul']
theorem tTx(hv:V≤ba8 E K D w A)(x:σ)(c:K):
  V.map (axis x c).toLinearMap≤ba8 E K D w A:=by
 rintro _ ⟨p,hp,rfl⟩
 have h:=(mem_restrictSupport_iff K).mp (hv hp)
 change axis x c p∈_
 rw[as_sum p,map_sum]
 apply Submodule.sum_mem
 intro d hd
 rw[tTy]
 apply Submodule.smul_mem
 apply(monomial_mem_restrictSupport _).mpr
 left
 obtain⟨h₁,h₂,h₃⟩:=h hd
 have ht (i:σ):(d.erase x) i≤d i:=by
  by_cases he:i=x
  · subst i;simp
  exact le_of_eq (Finsupp.erase_ne he)
 exact⟨(Nat.add_le_add (Nat.add_le_add (ht _) (ht _)) (ht _)).trans h₁,
  (Nat.add_le_add (ht _) (Nat.mul_le_mul_left _ (ht _))).trans h₂,
  fun i=>(ht _).trans (h₃ i)⟩
theorem tTv(e:(τ ⊕ ν) ≃ σ)(x:τ)(c:K)(p:MvPolynomial σ K):
  dIt e K (axis (e (.inl x)) c p) =
   axis x (algebraMap K (Param K ν) c) (dIt e K p):=by
 induction p using MvPolynomial.induction_on with
 | C r=>
  have he:dIt e K (C r)=C (algebraMap K (Param K ν) r):=
   (dIt e K).commutes r
  rw[axis,aeval_C,algebraMap_eq,he,axis,aeval_C,algebraMap_eq]
 | add p q hp hq=>rw[map_add,map_add,hp,hq,map_add,map_add]
 | mul_X p i hp=>
  rw[map_mul,map_mul,hp,map_mul,map_mul]
  congr 1
  obtain⟨v,rfl⟩:=e.surjective i
  cases v with
  | inl k=>
   by_cases hk:k=x
   · subst k
     rw[axis,aeval_X,if_pos rfl,tTz,axis,aeval_X,if_pos rfl]
     exact(dIt e K).commutes c
   · simp[axis,tTz,hk]
  | inr k=>
   change dIt e K (axis _ _ (swV e K k)) =
    axis _ _ (dIt e K (swV e K k))
   rw[tTA,AlgHom.commutes]
   have he:axis (e (.inl x)) c (swV e K k)=swV e K k:=by
    simp[axis,swV]
   rw[he,tTA]
theorem tTB(e:(τ ⊕ ν) ≃ σ)(V:Submodule K (MvPolynomial σ K))
  (x:τ)(c:K):
  fyZ (Param K ν) (dIt e K) (V.map (axis (e (.inl x)) c).toLinearMap) ≤
   (fyZ (Param K ν) (dIt e K) V).map
    (axis x (algebraMap K (Param K ν) c)).toLinearMap:=by
 apply Submodule.span_le.mpr
 rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
 exact⟨_,fyF (Param K ν) (dIt e K) hp,(tTv e x c p).symm⟩
variable[Fintype τ][Fintype κ][Fintype ν][Fintype ι]
theorem Aligned.tTc(h:Aligned E F e j)(ord:MonomialOrder τ)
  [Module.Finite K V](hv:V≤ba8 E K D w A)(x:τ)(c:K):
  finrank K (V.map (axis (e (.inl x)) c).toLinearMap) ≤
   (∏i,(gone j A i+1))*finrank (Param K ν)
    ((fyZ (Param K ν) (dIt e K) V).map
     (axis x (algebraMap K (Param K ν) c)).toLinearMap):=by
 exact(h.rank ord (tTx hv _ _)).trans
  (Nat.mul_le_mul_left _ (Submodule.finrank_mono (tTB e V x c)))
end baw.baA
end
end
section
noncomputable section
namespace baw.baA
open Finset MvPolynomial Module a6D.Sections
open scoped Classical
variable{σ τ ι κ ν K:Type} [Field K]
variable{E:(Fin 3 ⊕ ι) ≃ σ}{F:(Fin 3 ⊕ κ) ≃ τ}{e:(τ ⊕ ν) ≃ σ}
variable{j:(κ ⊕ ν) ≃ ι}{A:ι→ℕ}{D w:ℕ}
variable{V:Submodule K (MvPolynomial σ K)}{ρ:Type*}
private theorem kBH{s:Finset ρ}{u v:ρ→ℕ}{r r' a b m n z:ℕ}
  (hr:r≤r' + ∑i∈s,u i)(hv:∀i∈s,u i≤ m*v i)
  (h:n.factorial*(a * ∑i∈s,v i)≤b*z):
  a*n.factorial*r≤a*n.factorial*r'+b*m*z:=by
 apply(Nat.mul_le_mul_left (a*n.factorial) hr).trans
 rw[mul_add]
 apply Nat.add_le_add_left
 have hx:=Finset.sum_le_sum hv
 rw[←Finset.mul_sum] at hx
 apply(Nat.mul_le_mul_left (a*n.factorial) hx).trans
 simpa only[mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_left m h
variable[Fintype τ][Fintype κ][Fintype ν][Fintype ι]
variable{H:Submodule (Param K ν) (MvPolynomial τ (Param K ν))}
variable{n a b:ℕ}{d:ℕ→ℕ}
theorem Aligned.rpW(h:Aligned E F e j)(ord:MonomialOrder τ)
  [Module.Finite K V](hv:V≤ba8 E K D w A)
  (s:Finset ρ)(j₀:ρ→τ)(c:ρ→K)(hd:Fintype.card τ=n+1)
  (hstage:aCN H (enlarge (fyZ (Param K ν) (dIt e K) V)) ⊥ (n+1) d)
  (hpair:Set.InjOn (fun i=>(j₀ i,c i)) ↑s)
  (hab:(∏i∈s,two (Param K ν) (factor (j₀ i)
   (algebraMap K (Param K ν) (c i))))^a≤H^b):
  a*n.factorial*finrank K V ≤
   a*n.factorial*finrank K (aqm V
    (∏i∈s,factor (e (.inl (j₀ i))) (c i))) +
   b*(∏i,(gone j A i+1))*d n:=by
 have hp:Set.InjOn (fun i=>(e (.inl (j₀ i)),c i)) ↑s:=by
  intro i hi l hl he
  apply hpair hi hl
  simpa only[Prod.mk.injEq,Equiv.apply_eq_iff_eq,Sum.inl.injEq] using he
 have hs:=tSV V s (fun i=>e (.inl (j₀ i))) c hp
 have hb:=tTd s j₀ (fun i=>algebraMap K (Param K ν) (c i))
  hd (Nat.zero_lt_succ _) hstage hab
 exact kBH (m:= ∏i,(gone j A i+1)) hs
  (fun i _=>h.tTc ord hv (j₀ i) (c i)) hb
end baw.baA
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace baw.baA
open Finset MvPolynomial Module a6D.Sections
open scoped Classical
variable{K σ:Type} [Field K]{U V:Submodule K (MvPolynomial σ K)}
private theorem tTO(W:Submodule K (MvPolynomial σ K))[Module.Finite K W]
  (f:MvPolynomial σ K →ₗ[K] MvPolynomial σ K):
  finrank K (W.map f)+finrank K (W⊓LinearMap.ker f:Submodule K (MvPolynomial σ K)) =
   finrank K W:=by
 have h:=(f.domRestrict W).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,(W.equivSubtypeMap _).finrank_eq] at h
 have he:(LinearMap.ker (f.domRestrict W)).map W.subtype=W⊓LinearMap.ker f:=by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact⟨y.property,hy⟩
  · rintro ⟨h₁,h₂⟩
    exact⟨⟨x,h₁⟩,h₂,rfl⟩
 rwa[he] at h
private theorem tTN{W:Submodule K (MvPolynomial σ K)} [Module.Finite K W]
  (x:σ)(c:K)(hU:U≤W)(hV:V≤W)(hm:∀p∈U,MvPolynomial.X x*p∈W):
  finrank K U+finrank K (V.map (axis x c).toLinearMap)≤finrank K W:=by
 let g:=factor x c
 let φ:=(axis x c).toLinearMap
 have hmul:U.map (LinearMap.mulLeft K g)≤W⊓LinearMap.ker φ:=by
  rintro _ ⟨p,hp,rfl⟩
  constructor
  · change (MvPolynomial.X x-C c)*p∈W
    rw[sub_mul,C_mul']
    exact W.sub_mem (hm p hp) (W.smul_mem c (hU hp))
  · change axis x c (factor x c*p)=0
    rw[_root_.map_mul,tSP,zero_mul]
 have hinj:Function.Injective (LinearMap.mulLeft K g):=fun _ _ h=>
  mul_left_cancel₀ (lMU x c) h
 have hr:=(U.equivMapOfInjective (LinearMap.mulLeft K g) hinj).finrank_eq
 have hm':=Submodule.finrank_mono hmul
 have hv':=Submodule.finrank_mono (Submodule.map_mono (f:=φ) hV)
 have hc:=tTO W φ
 change finrank K U+finrank K (V.map φ)≤finrank K W
 omega
variable{e:(Fin 3 ⊕ Fin 2) ≃ σ}{D w:ℕ}{A:Fin 2→ℕ}
private theorem lLR(e:(Fin 3 ⊕ Fin 2) ≃ σ)(j:Fin 2):
  (MvPolynomial.X (rqv e j):MvPolynomial σ K) ∈
   ba8 e K 0 0 (fun i=>if i=j then 1 else 0):=by
 apply(monomial_mem_restrictSupport K).mpr
 left
 fin_cases j<;>simp[box,rqG,rqv,Finsupp.single_apply]
private theorem tTM[Module.Finite K V](hV:V≤ba8 e K D w A)
  (j:Fin 2)(c:K)(n:ℕ):
  ∃W:Submodule K (MvPolynomial σ K),Module.Finite K W∧V≤W ∧
   W≤ba8 e K D w (fun i=>A i+if i=j then n else 0) ∧
   (∀p∈W,dIt e K p∈fyZ (Param K (Fin 2)) (dIt e K) V) ∧
   n*finrank K (V.map (axis (rqv e j) c).toLinearMap)≤finrank K W:=by
 induction n with
 | zero=>
  refine⟨V,inferInstance,le_rfl,?_,fun _ hp=>fyF _ _ hp,by simp⟩
  simpa using hV
 | succ n ih=>
  obtain⟨U,hf,hU,hu,hg,hr⟩:=ih
  letI:Module.Finite K U:=hf
  let x:=rqv e j
  let W:=U⊔U.map (LinearMap.mulLeft K (MvPolynomial.X x))
  letI:Module.Finite K W:=by unfold W;infer_instance
  have hu':U≤W:=le_sup_left
  refine⟨W,inferInstance,hU.trans hu',?_,?_,?_⟩
  · refine sup_le (hu.trans (hJf e le_rfl le_rfl ?_)) ?_
    · intro i
      split<;>omega
    rintro _ ⟨p,hp,rfl⟩
    apply hJf e (show 0+D≤D by omega) (show 0+w≤w by omega) _
     (tSW e (lLR e j) (hu hp))
    intro i
    split<;>omega
  · intro p hp
    obtain⟨f,hf,g,⟨a,ha,rfl⟩,rfl⟩:=Submodule.mem_sup.mp hp
    rw[_root_.map_add]
    apply Submodule.add_mem _ (hg _ hf)
    change dIt e K (swV e K j*a)∈_
    rw[_root_.map_mul,tTA,←Algebra.smul_def]
    exact Submodule.smul_mem _ _ (hg _ ha)
  · rw[Nat.succ_mul]
    apply le_trans (Nat.add_le_add_right hr _)
    exact tTN _ c hu' (hU.trans hu') (fun p hp=>
     (show U.map (LinearMap.mulLeft K (MvPolynomial.X x))≤W from le_sup_right) ⟨p,hp,rfl⟩)
theorem sBX{a b c:ℕ}(h:∀n:ℕ,n*a≤(c+n)*b):a≤b:=by
 by_contra! hl
 have hs:=h (c*b+1)
 have ht:=Nat.mul_le_mul_left (c*b+1) (show b+1≤a by omega)
 rw[Nat.add_mul c] at hs
 rw[Nat.mul_add,mul_one] at ht
 omega
end baw.baA
end
noncomputable section
namespace ahk.Geo
open baw baw.baA baw.avW a6D.Sections Module
open scoped Classical
theorem tTo{V:System} [Module.Finite Ω V]
  (hv:V≤ba8 slots Ω 88021 28892 baD.aEO)
  (j:Fin 2)(c:Ω):
  finrank Ω (V.map (axis (rqv slots j) c).toLinearMap) ≤
   (baD.aEO (1-j)+1) *
    finrank (Generic 2) (fyZ (Generic 2) (dIt slots Ω) V):=by
 apply sBX (c:=baD.aEO j+1)
 intro n
 obtain⟨W,hf,_,hw,hg,hr⟩:=tTM hv j c n
 letI:Module.Finite Ω W:=hf
 have hle:fyZ (Generic 2) (dIt slots Ω) W ≤
   fyZ (Generic 2) (dIt slots Ω) V:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨p,hp,rfl⟩
  exact hg p hp
 have h:=fyw.rank MonomialOrder.lex hw
 rw[Fin.prod_univ_two] at h
 have hp:(gone fy2 (fun i=>baD.aEO i+if i=j then n else 0) 0+1) *
   (gone fy2 (fun i=>baD.aEO i+if i=j then n else 0) 1+1) =
   (baD.aEO j+1+n)*(baD.aEO (1-j)+1):=by
  have ho (u:Fin 2):fy2 (.inr u)=u:=by fin_cases u<;>rfl
  fin_cases j<;>norm_num[gone,ho,baD.aEO]<;>ring
 rw[hp] at h
 rw[←Nat.mul_assoc (baD.aEO j+1+n)]
 exact hr.trans (h.trans (Nat.mul_le_mul_left _ (Submodule.finrank_mono hle)))
end ahk.Geo
end
end
section
noncomputable section
namespace baw.baA
section
open Finset
private theorem tTJ{ρ:ℚ}(hρ:0≤ρ):
  (ρ.den:ℚ)*ρ=(ρ.num.toNat:ℚ):=by
 rw[Rat.den_mul_eq_num,←Int.cast_natCast,Int.toNat_of_nonneg (Rat.num_nonneg.mpr hρ)]
private theorem tTK{ρ:ℚ}(hρ:0≤ρ){a b:ℕ}
  (h:(a:ℚ)≤ρ*(b:ℚ)):ρ.den*a≤ρ.num.toNat*b:=by
 have hh:=mul_le_mul_of_nonneg_left h (Nat.cast_nonneg ρ.den)
 rw[←mul_assoc,tTJ hρ] at hh
 exact_mod_cast hh
private theorem tTL{ρ u v:ℚ}(hρ:0≤ρ)
  (h:(ρ.den:ℚ)*u≤(ρ.num.toNat:ℚ)*v):u≤ρ*v:=by
 apply(mul_le_mul_iff_right₀ (show(0:ℚ)<ρ.den from Nat.cast_pos.mpr ρ.den_pos)).mp
 rwa[←mul_assoc,tTJ hρ]
theorem rqo{D H ρ:ℚ}{k:ℕ}{q:ℕ→ℚ}
  (hD:0<D)(h:(∑i∈range k,q i)+H≤ρ*D):
  (∑i∈range k,1/88024*normalized (q i) D)≤ρ-H/D:=by
 have hs:(∑i∈range k,1/88024*normalized (q i) D)=(∑i∈range k,q i)/D:=by
  rw[Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro i _
  unfold normalized
  ring
 rw[hs,le_sub_iff_add_le,←add_div,div_le_iff₀ hD]
 exact h
end
section
open Module Finset MvPolynomial
open scoped Classical Pointwise
universe uK
variable{σ ι K:Type uK} [Field K][Fintype σ]
variable(E:(Fin 3 ⊕ ι) ≃ σ){A A':ι→ℕ}{ρ:ℚ}{D w:ℕ}
variable{V:Submodule K (MvPolynomial σ K)}
/-- Enlarge the one-step exponents before comparing with the rational box. -/
theorem tTG(hv:V≤ba8 E K D w A')
  (hj:(D:ℚ)+3≤ρ*88024)(hi:(w:ℚ)+3≤ρ*28896)
  (hs:∀i,(A' i:ℚ)+1≤ρ*((A i:ℚ)+1)):
  (∀g∈enlarge V,(wt (fsQ E) g:ℚ)≤ρ*88024) ∧
  (∀g∈enlarge V,(wt (fsP E) g:ℚ)≤ρ*28896) ∧
  (∀g∈enlarge V, ∀i,(wt (fsT E i) g:ℚ)≤ρ*((A i:ℚ)+1)):=by
 have he:enlarge V≤ba8 E K (D+3) (w+3) (fun i=>A' i+1):=
  fyB E hv le_rfl le_rfl (fun _=>le_rfl)
 refine⟨fun g hg=>le_trans ?_ hj,fun g hg=>le_trans ?_ hi,fun g hg i=>le_trans ?_ (hs i)⟩
 · exact_mod_cast ((ba9 E).mp (he hg)).1
 · exact_mod_cast ((ba9 E).mp (he hg)).2.1
 · exact_mod_cast ((ba9 E).mp (he hg)).2.2 i
end
section
open Module Finset MvPolynomial abk.Geometry
open scoped Classical Pointwise
section
universe uK
variable{σ ι K:Type uK} [Field K][Fintype σ][Fintype ι]
local notation "R" => MvPolynomial σ K
variable(E:(Fin 3 ⊕ ι) ≃ σ){A:ι→ℕ}{ρ:ℚ}{f:MvPolynomial σ K}
theorem tTH(hρ:0≤ρ)
  (hj:(wt (fsQ E) f:ℚ)≤ρ*88024)
  (hi:(wt (fsP E) f:ℚ)≤ρ*28896)
  (hs:∀i,(wt (fsT E i) f:ℚ)≤ρ*((A i:ℚ)+1)):
  (aDf E f)^ρ.den≤(fy4 E K A)^ρ.num.toNat:=by
 have hj':=tTK hρ (b:=88024) (a:=wt (fsQ E) f) (by simpa using hj)
 have hi':=tTK hρ (b:=28896) (a:=wt (fsP E) f) (by simpa using hi)
 have hs' (i:ι):ρ.den*wt (fsT E i) f≤ρ.num.toNat*(A i+1):=
  tTK hρ (by simpa only[Nat.cast_add,Nat.cast_one] using hs i)
 change _≤(ba8 E K 88024 (2*14448) (fun i=>A i+1))^ρ.num.toNat
 rw[hJg E (by decide)]
 intro g hg
 exact hJf E hj' hi' hs' (dJ7 E hg)
variable[Infinite K]{n:ℕ}
theorem tTI(hdim:dim (⊥ : Ideal R)≤n+2)(hρ:0≤ρ)
  (hj:(wt (fsQ E) f:ℚ)≤ρ*88024)
  (hi:(wt (fsP E) f:ℚ)≤ρ*28896)
  (hs:∀i,(wt (fsT E i) f:ℚ)≤ρ*((A i:ℚ)+1)):
  agx E (fy4 E K A) (n+1) f ≤
   ρ*mixed (⊥ : Ideal R) (fy4 E K A :: List.replicate (n+1) (fy4 E K A)):=by
 have hb:=hFj E K A
 have he:=fyP E f
 have hl:=hEW.replicate hb (n+1)
 have hd:dim (⊥ : Ideal R)≤(List.replicate (n+1) (fy4 E K A)).length+1:=by
  simpa using hdim
 have hh:=hJu hl hd (he.pow ρ.den) (hb.pow ρ.num.toNat)
  (tTH E hρ hj hi hs)
 rw[hJv hl hd he,hJv hl hd hb] at hh
 exact tTL hρ hh
end
section
universe uK
variable{σ ι K:Type uK} [Field K][Fintype σ][Fintype ι][Infinite K]
local notation "R" => MvPolynomial σ K
variable{M:Submodule K (MvPolynomial σ K)}
variable(E:(Fin 3 ⊕ ι) ≃ σ){A:ι→ℕ}{n:ℕ}{d:ℕ→ℕ}{ρ:ℚ}
/-- Shrinking the input system changes only the budget for common factors.
The index inequality continues to use the ambient padded box. -/
theorem rqw
  (p:aCN (fy4 E K A) M ⊥ (n+2) d)
  (hM:M≠ ⊥)(hinc:M≤fy4 E K A)
  (hI:kCm (fy4 E K A) n)
  (hρ:0≤ρ)
  (hρj:∀g∈M,(wt (fsQ E) g:ℚ)≤ρ*88024)
  (hρi:∀g∈M,(wt (fsP E) g:ℚ)≤ρ*28896)
  (hρs:∀g∈M, ∀i,(wt (fsT E i) g:ℚ)≤ρ*((A i:ℚ)+1)):
  ∃c:R,c≠0∧(∀g∈M,c∣g) ∧
   agx E (fy4 E K A) (n+1) c+(d 1:ℚ)≤ρ*d 0 ∧
   ∃S,tTs (aqm M c) n S ∧
    (d 0:ℚ)*(fee (fy4 E K A) S+(d 2:ℚ))≤(d 1:ℚ)^2:=by
 obtain⟨c,hc,hdiv,hpr⟩:=fzc hM
 let B:=fy4 E K A
 let N:=aqm M c
 have hN:N≠ ⊥ := fyL hM hdiv
 have hsub:N≤B:=fun _ hx=>fyM E hc (hinc hx)
 have:=p.good.2
 have:Module.Finite K N:=Submodule.finiteDimensional_of_le hsub
 have q:aCN B N ⊥ (n+2) d:=
  aCN.initial p.good p.fyA hN p.dim_le (p.agt.tTF hc hdiv) p.positive
 obtain⟨⟨f,hf⟩,ht,hz,hu⟩:=((fyT E hN).and
  (fyU q.fyA q.good q.free)).choose
 have hfree:=hpr.free ht.1
 have hstep:=hu.rank hz hf
 rw[bot_sup_eq] at hstep
 have hcap:=fyD E (m:=14448) (D:=88024) (by decide) (fun i=>A i+1) ht.1
 refine⟨c,hc,hdiv,?_,q.second hI (fyP E _) ht.2 hcap hf hstep hfree⟩
 have hb:=hz.aFO q.dim_le
 rw[bot_sup_eq] at hb
 obtain⟨htd,hval⟩:=(q.advance hfree hb hstep).fyK
 have he:agx E B (n+1) f=(d 1:ℚ):=by
  rw[deg,htd,mixed] at hval
  rw[agx,mixed,hcap.symbol q.fyA q.good (fyP E _) q.dim_le]
  exact hval
 change agx E B (n+1) c+(d 1:ℚ)≤_
 rw[←he]
 refine(aE5 E B q.good q.dim_le hc ht.1).trans ?_
 obtain⟨h0,hm⟩:=q.fyK
 rw[deg,h0,List.replicate_succ] at hm
 have hcf:c*f∈M:=hf
 exact(tTI E (n:=n) (A:=A) q.dim_le hρ
  (hρj _ hcf) (hρi _ hcf) (hρs _ hcf)).trans_eq (congrArg (ρ * ·) hm)
end
end
end baw.baA
end
end
section
noncomputable section
namespace baw.baA
section
open MvPolynomial
variable{σ K τ F:Type} [Field K][Field F][Algebra K F]
variable{V W:Submodule K (MvPolynomial σ K)}{g:MvPolynomial σ K}
variable{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}{x:MvPolynomial τ F}
/-- Multiplication by π g carries the enlarged restricted system back into
the enlarged original system. Consequently one can also remove x. -/
theorem tTt(hsub:V≤aqm W g):
  aqm (enlarge (fyZ F π V)) x ≤
   aqm (enlarge (fyZ F π W)) (π g*x):=by
 have hl:fyZ F π V≤aqm (fyZ F π W) (π g):=by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,hu,rfl⟩
  change π g*π u∈fyZ F π W
  rw[←_root_.map_mul]
  exact fyF F π (show g*u∈W from hsub hu)
 have hwide:enlarge (fyZ F π V)≤aqm (enlarge (fyZ F π W)) (π g):=by
  apply fyN
  intro u hu e he
  change π g*(u*monomial e 1)∈enlarge (fyZ F π W)
  rw[←mul_assoc]
  exact dOn (show π g*u∈fyZ F π W from hl hu) he
 intro z hz
 change π g*x*z∈enlarge (fyZ F π W)
 rw[mul_assoc]
 exact hwide (show x*z∈enlarge (fyZ F π V) from hz)
end
section
open Finset MvPolynomial abk.Geometry
open scoped Classical
variable{σ K L τ F:Type} [Field K][Field L][Algebra K L][Field F][Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable{w:σ→ℕ}{s t:ℕ}
variable{f g:MvPolynomial σ K}{x y:MvPolynomial τ F}
variable{I:Ideal (MvPolynomial σ K)}{J:Ideal (MvPolynomial τ F)}
variable{δ:MvPolynomial σ K →ₐ[K] L}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{ρ:MvPolynomial σ K →+* MvPolynomial σ L}
variable[Fintype σ]{N:Net K σ}
variable[Finite τ]{n b r:ℕ}
variable{c p:ℕ}{u:Finset σ}
variable{D:Submodule F (MvPolynomial τ F)}{S:List (Ideal (MvPolynomial τ F))} [Infinite F]
variable{ι:Type}{U:Finset ι}{J':ι→Ideal (MvPolynomial τ F)}{m:ι→ℕ}{v:ι→ℚ}
variable{V:Submodule K (MvPolynomial σ K)}
theorem pud.tTu(P:pud N π J (n+2) b)(hd:dim J=n)
  (hS:tTs (aqm (enlarge (fyZ F π V)) x) n S)
  (ht:t≤N.T)(hf:f≠0)(he:π f=x*y)
  (hg:g≠0)(hsub:V≤aqm (N.V t) g)
  (hout:g∉J.comap π):
  ((t-N.top (J.comap π)-van N (J.comap π) f:ℕ):ℚ)^2 ≤
   (S.map (P.T.mass n)).sum:=by
 let l:=t-N.top (J.comap π)-van N (J.comap π) f
 have hv:van N (J.comap π) g=0:=
  Nat.eq_zero_of_not_pos (mt (bcj N (P.prime.comap π) hg).mp hout)
 have hprod:π (g*f)=(π g*x)*y:=by rw[_root_.map_mul,he,mul_assoc]
 have ho':=P.adt t ht (π g*x) y (g*f) hprod (mul_ne_zero hg hf)
 rw[bci N _ hg hf,hv,zero_add] at ho'
 have ho:∀z∈aqm (enlarge (fyZ F π V)) x,P.T.order z l:=
  fun z hz=>ho' z (tTt (π:=π) (x:=x) hsub hz)
 by_cases hl:0<l
 · have h:=hS.nEq P.T (by rw[P.center,hd])
    (by rw[P.center];exact Ideal.span_le.mpr fun g hg=>P.acv _ _ (ho g hg) hl) l ho
   rwa[P.initial,mul_one] at h
 · change ((l:ℚ)^2)≤_
   rw[Nat.eq_zero_of_not_pos hl,Nat.cast_zero,zero_pow (by decide)]
   apply List.sum_nonneg
   intro q hq
   obtain⟨Q,hh,rfl⟩:=List.mem_map.mp hq
   exact P.T.nonneg (hS.has Q hh).2.2.le
theorem rqt
  (hD:amg D)(hd:∀i∈U,dim (J' i)=n)
  (hj:Set.InjOn J' U)
  (P:∀i,pud N π (J' i) (n+2) (m i))
  (hw:∀i∈U,0≤v i)(hm:∀i∈U,v i*m i≤deg (J' i) D)
  (hS:tTs (aqm (enlarge (fyZ F π V)) x) n S)
  (ht:t≤N.T)(hf:f≠0)(he:π f=x*y)
  (hg:g≠0)(hsub:V≤aqm (N.V t) g)
  (hout:∀i∈U,g∉(J' i).comap π):
  (∑i∈U,v i*((t-N.top ((J' i).comap π)-van N ((J' i).comap π) f:ℕ):ℚ)^2) ≤
   fee D S:=by
 refine collect (T:=fun i=>(P i).T) (v:=v) (n:=n) hD
  (fun Q hQ=>⟨(hS.has Q hQ).1,(hS.has Q hQ).2.2⟩) ?_ ?_ ?_ ?_
 · intro i hi;rw[(P i).center,hd i hi]
 · intro i hi j hk he
   change (P i).T.center=(P j).T.center at he
   rw[(P i).center,(P j).center] at he
   exact hj hi hk he
 · intro i hi
   rw[(P i).center]
   have hb:=(P i).bound
   rw[hd i hi] at hb
   exact(mul_le_mul_of_nonneg_left hb (hw i hi)).trans (hm i hi)
 · exact fun i hi=>mul_le_mul_of_nonneg_left
    ((P i).tTu (hd i hi) hS ht hf he hg hsub (hout i hi)) (hw i hi)
end
end baw.baA
end
end
section
noncomputable section
namespace a6D.Sections
open Finset baw baw.baA
open scoped Classical
variable{σ τ ι κ ν:Type} [Fintype τ]
variable{E:(Fin 3 ⊕ ι) ≃ σ}{F:(Fin 3 ⊕ κ) ≃ τ}
variable{e:(τ ⊕ ν) ≃ σ}{j:(κ ⊕ ν) ≃ ι}
private theorem tT7(e:(τ ⊕ ν) ≃ σ)(r:τ→ℕ)(y:τ):
  ∑x,r x*(Finsupp.single (e (.inl x)) 1:σ →₀ ℕ) (e (.inl y))=r y:=by
 simp[Finsupp.single_apply]
theorem rqD(h:Aligned E F e j)(r:τ→ℕ):
  ∑x,r x*fsQ E (Finsupp.single (e (.inl x)) 1) =
   r (rqG F 0)+r (rqG F 1)+r (rqG F 2):=by
 simp only[fsQ, ←h.jet,Nat.mul_add,Finset.sum_add_distrib,tT7]
theorem rqC(h:Aligned E F e j)(r:τ→ℕ):
  ∑x,r x*fsP E (Finsupp.single (e (.inl x)) 1) =
   r (rqG F 1)+2*r (rqG F 2):=by
 simp only[fsP, ←h.jet,Nat.mul_add,Finset.sum_add_distrib,tT7]
 rw[←tT7 e r (rqG F 2),Finset.mul_sum]
 exact congrArg (r (rqG F 1) + ·) (sum_congr rfl fun _ _=>Nat.mul_left_comm ..)
theorem rqE(h:Aligned E F e j)(r:τ→ℕ)(i:κ):
  ∑x,r x*fsT E (j (.inl i)) (Finsupp.single (e (.inl x)) 1) =
   r (rqv F i):=by
 simp only[fsT, ←h.seed,tT7]
theorem tT8(h:Aligned E F e j)(r:τ→ℕ)(i:ν):
  ∑x,r x*fsT E (j (.inr i)) (Finsupp.single (e (.inl x)) 1)=0:=by
 simp[fsT, ←h.param,Finsupp.single_apply]
end a6D.Sections
end
end
section
noncomputable section
open Finset
namespace ahk.Gap
/-- Below c a single transverse derivative controls the order. Between
c and two the multiplicity cap at a polar site is integral. -/
structure aeQ(E t A c:ℚ):Prop where
 one:1≤A
 aL6:E^2≤t*A^2*(E-1)
 line:(E*(t+2)≤t*A*(E+1)∧c^2≤t*(A*c-1))∨E≤A*(E-1)
variable{E t A c z:ℚ}
theorem aeQ.high(H:aeQ E t A c)(he:1<E)(ht:0<t)
  (hz:2≤z)(hl:A*z≤E):E*z^2≤t*((E+z-1)*(A*z)-E*z):=by
 have he':0<E:=by linarith
 have ha:0<A:=by linarith only[H.one]
 have hz':1≤z:=by linarith
 rcases H.line with hline|hline
 · have hcore:E*z≤t*((E+z-1)*A-E):=by
    rcases le_total E (t*A) with h|h
    · have h₁:=mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr h)
      linarith only[h₁,hline.1]
    · apply le_of_mul_le_mul_left _ ha
      have h₁:=mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h)
      linarith only[H.aL6,h₁]
   linarith only[mul_le_mul_of_nonneg_right hcore (show 0≤z by linarith)]
 · exact rpA.affine ⟨H.one,H.aL6,Or.inr hline⟩ he ht hz' hl
theorem aeQ.middle(H:aeQ E t A c)(he:3≤E)(ht:0<t)
  (h:E*(t+2)≤t*A*(E+1)∧c^2≤t*(A*c-1))
  (h₂:A*(E-1)≤E)(hl:c≤z)(hu:z≤2):
  z^2≤t*(A*z-1):=by
 have ha:0≤A:=by linarith only[H.one]
 have hA:2*A≤E:=by nlinarith only[mul_nonneg ha (sub_nonneg.mpr he),h₂]
 have h4:4≤t*(2*A-1):=by
  apply le_of_mul_le_mul_left _ (show 0<E by linarith)
  linarith only[h.1,mul_le_mul_of_nonneg_left hA ht.le]
 rcases le_total (z+c) (t*A) with h₀|h₀
 · linarith only[mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h₀),h.2]
 · have hh:t*A≤z+2:=by linarith only[hl,hu,h₀]
   linarith only[mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hh),h4]
theorem aeQ.aaS(H:aeQ E t A c)(he:1<E)(ht:0<t)
  (hz:1≤z)(hl:E≤A*z):E*z^2≤t*(A*z*(A*z-1)):=by
 have he':0<E:=by linarith
 have hz':0<z:=by linarith
 have ha:0<A:=by linarith only[H.one]
 apply le_of_mul_le_mul_left _ he'
 have h₁:=mul_le_mul_of_nonneg_right H.aL6 (sq_nonneg z)
 have h₂:=mul_le_mul_of_nonneg_right hl (show 0≤t*A*z by positivity)
 linarith only[h₁,h₂]
theorem aeQ.support(H:aeQ E t A c)(he₀:3≤E)(ht:0<t)
  (hz:1≤z)(hz₀:c≤z):
  ∃c:ℚ,0<c∧ ∀m f:ℚ,m*(m-1)≤f→((m≤z∧(z<2→m≤1))∨E*(m-1)≤f) →
   c*(m-A*z)≤t*f-E*z^2:=by
 have he:1<E:=by linarith
 by_cases hstrong:E≤A*(E-1)
 · obtain⟨d,hd,hs⟩:=rpA.support ⟨H.one,H.aL6,Or.inr hstrong⟩ he ht hz
   exact⟨d,hd,fun m f hq hm=>hs m f hq (hm.imp_left And.left)⟩
 by_cases hsmall:z<2
 · have hh:=H.middle he₀ ht (H.line.resolve_right hstrong)
    (le_of_not_ge hstrong) hz₀ hsmall.le
   refine⟨t*E,mul_pos ht (by linarith),?_⟩
   intro m f hq hm
   have hfm:E*(m-1)≤f:=by
    rcases hm with hm|hm
    · have h₀:0≤E-m:=by linarith only[hm.2 hsmall,he]
      linarith only[mul_nonneg h₀ (sub_nonneg.mpr (hm.2 hsmall)),hq]
    exact hm
   linarith only[mul_le_mul_of_nonneg_left hh (show 0≤E by linarith),
    mul_le_mul_of_nonneg_left hfm ht.le]
 have htwo:=le_of_not_gt hsmall
 rcases le_total (A*z) E with hl|hl
 · refine⟨t*(E+z-1),mul_pos ht (by linarith), ?_⟩
   intro m f hq hm
   have hze:z≤E:=by
    have h:=mul_le_mul_of_nonneg_right H.one (show 0≤z by linarith)
    linarith only[h,hl]
   have hbound:(E+z-1)*m-E*z≤f:=by
    rcases hm with hm|hm
    · replace hm:=hm.1
      have h:=mul_nonneg (sub_nonneg.mpr (hm.trans hze)) (sub_nonneg.mpr hm)
      linarith only[h,hq]
    · rcases le_total E m with h|h
      · have hh:=mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hze.trans h))
        linarith only[hh,hq]
      · have hh:=mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr h)
        linarith only[hh,hm]
   linarith only[H.high he ht htwo hl,mul_le_mul_of_nonneg_left hbound ht.le]
 · refine⟨t*(2*A*z-1),mul_pos ht (by linarith only[he,hl]), ?_⟩
   intro m f hq _
   have h:=mul_nonneg ht.le (sq_nonneg (m-A*z))
   linarith only[H.aaS he ht hz hl,mul_le_mul_of_nonneg_left hq ht.le,h]
variable{ι:Type*}{I:Finset ι}{weight m f:ι→ℚ}
variable {W a V y «Y» : ℚ}
def top («Y» c : ℚ) := c * «Y» * (100/109)
def rpC («Y» c y m : ℚ) : Prop :=
 (m ≤ y/«Y» ∧ (y/«Y» < 2 → m ≤ 1)) ∧
 (c ≤ y/«Y» → m ≤ y/top «Y» c ∧ (y/top «Y» c < 2 → m ≤ 1))
structure Tilt (E W V a «Y» c η : ℚ) : Prop where
 save : 1 ≤ a * «Y» * η
 budget : 2*E*V*«Y» ≤ W*a
 rate : aeQ E (W/(V*(top «Y» c)^2)) (a*top «Y» c) (109/100)
structure a4v (I : Finset ι) (weight m f : ι → ℚ) (E V y «Y» c : ℚ) : Prop where
 degree : «Y» ≤ y
 aL6:∀i∈I,m i*(m i-1)≤f i
 low : y/«Y» < c → ∀ i ∈ I, m i ≤ 1
 alt : ∀ i ∈ I, rpC «Y» c y (m i) ∨ E*(m i-1) ≤ f i
 rpM:(∑i∈I,weight i*f i)≤E*V*y^2
theorem a4v.bound (B : a4v I weight m f E V y «Y» c)
  (he : 3 ≤ E) (hV : 0 < V) (hY : 0 < «Y») (hW : 0 < W)
  (hw:∀i∈I,0≤weight i)(hm:W≤ ∑i∈I,weight i)
  (H : aeQ E (W/(V*«Y»^2)) (a*«Y») c) :
  (∑i∈I,weight i*m i)≤(∑i∈I,weight i)*(a*y):=by
 let t := W/(V*«Y»^2)
 let z := y/«Y»
 have ht:0<t:=by unfold t;positivity
 have hz:1≤z:=(one_le_div hY).mpr B.degree
 by_cases hlow:z<c
 · have hunit:1≤a*y:=by
    have hc:=one_le_mul_of_one_le_of_one_le H.one hz
    have hzy : a*«Y»*z = a*y := by unfold z; field_simp
    rwa[hzy] at hc
   rw[sum_mul]
   exact sum_le_sum fun i hi=>mul_le_mul_of_nonneg_left
    ((B.low hlow i hi).trans hunit) (hw i hi)
 obtain⟨d,hd,hs⟩:=H.support he ht hz (le_of_not_gt hlow)
 have hlocal:∀i∈I,d*(weight i*m i-weight i*(a*y)) ≤
   t*(weight i*f i)-weight i*(E*z^2):=by
  intro i hi
  have h:=mul_le_mul_of_nonneg_left (hs _ _ (B.aL6 i hi) ((B.alt i hi).imp_left And.left)) (hw i hi)
  have heq : a*«Y»*z = a*y := by unfold z; field_simp
  rw[←heq]
  change weight i * (d*(m i-a*«Y»*z)) ≤ weight i * (t*f i-E*z^2) at h
  linarith only[h]
 have hsum:=sum_le_sum hlocal
 simp only[←mul_sum,sum_sub_distrib, ←sum_mul] at hsum
 have he':0<E:=by linarith
 have hbez:t*(∑i∈I,weight i*f i)≤(∑i∈I,weight i)*(E*z^2):=by
  calc
   _≤t*(E*V*y^2):=mul_le_mul_of_nonneg_left B.rpM ht.le
   _=W*(E*z^2):=by unfold t z;field_simp
   _≤_:=mul_le_mul_of_nonneg_right hm (by positivity)
 exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (hsum.trans (sub_nonpos.mpr hbez)) hd)
structure rpz(E t A c η:ℚ):Prop where
 one:9/10≤A
 save:1≤A*η
 mid:c^2≤t*(A*c-1)
 high:2*E≤t*A*(2*A-1)
 budget:2*E≤t*A
variable{η:ℚ}
theorem rpz.middle(H:rpz E t A c η)(he:3≤E)(ht:0<t)
  (hl:c≤z)(hu:z≤2):z^2≤t*(A*z-1):=by
 have h4:4≤t*(2*A-1):=by
  have h₁:=mul_nonneg ht.le (show 0≤4*A-3 by linarith only[H.one])
  linarith only[h₁,H.budget,he]
 rcases le_total (z+c) (t*A) with h|h
 · linarith only[mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h),H.mid]
 · have hh:t*A≤z+2:=by linarith only[hl,hu,h]
   linarith only[mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hh),h4]
theorem rpz.aaS(H:rpz E t A c η)(ht:0<t)(hz:2≤z):
  E*z^2≤t*(A*z*(A*z-1)):=by
 have ha:0<A:=by linarith only[H.one]
 have hz₀:0≤z:=by linarith only[hz]
 have h₁:=mul_le_mul_of_nonneg_right H.high (sq_nonneg z)
 have h₂:=mul_nonneg (sub_nonneg.mpr hz) (show 0≤t*A*z by positivity)
 linarith only[h₁,h₂]
theorem rpz.support(H:rpz E t A c η)(he₀:3≤E)(ht:0<t)
  (hz₀:c≤z):
  ∃d:ℚ,0<d∧ ∀m f:ℚ,m*(m-1)≤f→((m≤z∧(z<2→m≤1))∨E*(m-1)≤f) →
   d*(m-A*z)≤t*f-E*z^2:=by
 have he:1<E:=by linarith
 by_cases hsmall:z<2
 · have hh:=H.middle he₀ ht hz₀ hsmall.le
   refine⟨t*E,mul_pos ht (by linarith),?_⟩
   intro m f hq hm
   have hfm:E*(m-1)≤f:=by
    rcases hm with hm|hm
    · have h₀:0≤E-m:=by linarith only[hm.2 hsmall,he]
      linarith only[mul_nonneg h₀ (sub_nonneg.mpr (hm.2 hsmall)),hq]
    exact hm
   linarith only[mul_le_mul_of_nonneg_left hh (show 0≤E by linarith),
    mul_le_mul_of_nonneg_left hfm ht.le]
 have htwo:=le_of_not_gt hsmall
 have hA:0<2*A*z-1:=by
  linarith only[mul_le_mul htwo H.one (by norm_num:(0:ℚ)≤9/10) (by linarith only[htwo]:0≤z)]
 refine⟨t*(2*A*z-1),mul_pos ht hA, ?_⟩
 intro m f hq _
 have h:=mul_nonneg ht.le (sq_nonneg (m-A*z))
 linarith only[H.aaS ht htwo,mul_le_mul_of_nonneg_left hq ht.le,h]
theorem a4v.av2 (B : a4v I weight m f E V y «Y» c)
  (he : 3 ≤ E) (hV : 0 < V) (hY : 0 < «Y») (hW : 0 < W)
  (hw:∀i∈I,0≤weight i)(hm:W≤ ∑i∈I,weight i)
  (H : rpz E (W/(V*«Y»^2)) (a*«Y») c η)
  (cap : y/«Y» < η → y/«Y» < c → (∑ i ∈ I, weight i*m i) ≤ 2*E*V*«Y»*y) :
  (∑i∈I,weight i*m i)≤(∑i∈I,weight i)*(a*y):=by
 let t := W/(V*«Y»^2)
 let z := y/«Y»
 have ht:0<t:=by unfold t;positivity
 have ha : 0 < a := pos_of_mul_pos_left (by linarith only [H.one] : 0 < a*«Y») hY.le
 have hy:=hY.trans_le B.degree
 by_cases hs:z<η∧z<c
 · apply(cap hs.1 hs.2).trans
   have hp : 2*E*V*«Y» ≤ W*a := by
    have hh:=H.budget
    change 2*E ≤ W/(V*«Y»^2)*(a*«Y») at hh
    field_simp at hh
    linarith only[hh]
   exact(mul_le_mul_of_nonneg_right hp hy.le).trans (by
    rw[mul_assoc]
    exact mul_le_mul_of_nonneg_right hm (by positivity))
 by_cases hlow:z<c
 · have hunit:1≤a*y:=by
    have hc:=H.save.trans (mul_le_mul_of_nonneg_left (le_of_not_gt (fun h=>hs ⟨h,hlow⟩))
     (show 0 ≤ a*«Y» by positivity))
    have hzy : a*«Y»*z = a*y := by unfold z; field_simp
    rwa[hzy] at hc
   rw[sum_mul]
   exact sum_le_sum fun i hi=>mul_le_mul_of_nonneg_left
    ((B.low hlow i hi).trans hunit) (hw i hi)
 obtain⟨d,hd,hs'⟩:=H.support he ht (le_of_not_gt hlow)
 have hlocal:∀i∈I,d*(weight i*m i-weight i*(a*y)) ≤
   t*(weight i*f i)-weight i*(E*z^2):=by
  intro i hi
  have h:=mul_le_mul_of_nonneg_left (hs' _ _ (B.aL6 i hi) ((B.alt i hi).imp_left And.left)) (hw i hi)
  have heq : a*«Y»*z = a*y := by unfold z; field_simp
  rw[←heq]
  change weight i * (d*(m i-a*«Y»*z)) ≤ weight i * (t*f i-E*z^2) at h
  linarith only[h]
 have hsum:=sum_le_sum hlocal
 simp only[←mul_sum,sum_sub_distrib, ←sum_mul] at hsum
 have he':0<E:=by linarith
 have hbez:t*(∑i∈I,weight i*f i)≤(∑i∈I,weight i)*(E*z^2):=by
  calc
   _≤t*(E*V*y^2):=mul_le_mul_of_nonneg_left B.rpM ht.le
   _=W*(E*z^2):=by unfold t z;field_simp
   _≤_:=mul_le_mul_of_nonneg_right hm (by positivity)
 exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (hsum.trans (sub_nonpos.mpr hbez)) hd)
theorem a4v.aOD (B : a4v I weight m f E V y «Y» c)
  (he : 3 ≤ E) (hV : 0 < V) (hY : 0 < «Y») (hW : 0 < W) (ha : 0 < a)
  (hw:∀i∈I,0≤weight i)(hm:W≤ ∑i∈I,weight i)
  (H : Tilt E W V a «Y» c η)
  (cap : y/«Y» < η → y/«Y» < c → (∑ i ∈ I, weight i*m i) ≤ 2*E*V*«Y»*y) :
  (∑i∈I,weight i*m i)≤(∑i∈I,weight i)*(a*y):=by
 have hy:=hY.trans_le B.degree
 by_cases hlow : y/«Y» < c
 · by_cases hs : y/«Y» < η
   · apply(cap hs hlow).trans
     exact(mul_le_mul_of_nonneg_right H.budget hy.le).trans (by
      rw[mul_assoc]
      exact mul_le_mul_of_nonneg_right hm (by positivity))
   have hunit:1≤a*y:=by
    have hu:=H.save.trans (mul_le_mul_of_nonneg_left (le_of_not_gt hs)
     (show 0 ≤ a*«Y» by positivity))
    rwa [show a*«Y»*(y/«Y») = a*y by field_simp] at hu
   rw[sum_mul]
   exact sum_le_sum fun i hi=>mul_le_mul_of_nonneg_left
    ((B.low hlow i hi).trans hunit) (hw i hi)
 have hu : 0 < top «Y» c := pos_of_mul_pos_right
  (lt_of_lt_of_le zero_lt_one H.rate.one) ha.le
 have hu₀ : 109/100 ≤ y / top «Y» c := by
  rw[le_div_iff₀ hu,top]
  linarith only[(le_div_iff₀ hY).mp (le_of_not_gt hlow)]
 have B' : a4v I weight m f E V y (top «Y» c) (109/100) := by
  refine⟨(one_le_div hu).mp (by linarith only[hu₀]),B.aL6,?_,?_,B.rpM⟩
  · exact fun h=>False.elim ((not_lt.mpr hu₀) h)
  intro i hi
  apply(B.alt i hi).imp_left
  intro h
  have hc:=h.2 (le_of_not_gt hlow)
  refine⟨hc,fun _=> ?_⟩
  rwa [show top (top «Y» c) (109/100) = top «Y» c by unfold top; ring]
 exact B'.bound he hV hu hW hw hm H.rate
end ahk.Gap
end
noncomputable section
namespace ahk.Geo.rek
open Finset MvPolynomial baw baw.baA
open scoped Classical Pointwise
variable{w:(Fin 5 →₀ ℕ)→ℕ}{i:Fin 5}{F H:R}
theorem rpU(hw:∀a b,w (a+b)=w a+w b)(F:R)(i:Fin 5):
  wt w (pderiv i F)≤wt w F:=by
 refine Finset.sup_le fun d hd=> ?_
 have ht:w (d+Finsupp.single i 1)≤wt w F:=Finset.le_sup (f:=w) (rqz hd)
 rw[hw] at ht
 omega
theorem product(hw:∀a b,w (a+b)=w a+w b)(F H:R):
  wt w (F*H)≤wt w F+wt w H:=by
 refine Finset.sup_le fun d hd=> ?_
 obtain⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp (MvPolynomial.support_mul F H hd)
 rw[hw]
 exact Nat.add_le_add (Finset.le_sup (f:=w) ha) (Finset.le_sup (f:=w) hb)
theorem difference(w:(Fin 5 →₀ ℕ)→ℕ)(F H:R):
  wt w (F-H)≤ max (wt w F) (wt w H):=by
 refine Finset.sup_le fun d hd=> ?_
 by_cases hd₁:d∈F.support
 · exact(Finset.le_sup (f:=w) hd₁).trans (le_max_left ..)
 have hd₂:d∈H.support:=by
  rw[mem_support_iff] at hd hd₁ ⊢
  rw[coeff_sub,not_ne_iff.mp hd₁,zero_sub] at hd
  exact neg_ne_zero.mp hd
 exact(Finset.le_sup (f:=w) hd₂).trans (le_max_right ..)
theorem rp6(h:wt (fsQ slots) F≤1):
  wt (fsQ slots) (pderiv 2 F)=0:=by
 apply Nat.eq_zero_of_le_zero
 refine Finset.sup_le fun d hd=> ?_
 have ht:=(Finset.le_sup (f:=fsQ slots) (rqz hd)).trans h
 rw[bcs,show fsQ slots (Finsupp.single 2 1)=1 by
  change (Finsupp.single (2:Fin 5) (1:ℕ)) 0+(Finsupp.single (2:Fin 5) 1) 1+(Finsupp.single (2:Fin 5) 1) 2=1
  simp[Finsupp.single_apply]] at ht
 omega
theorem top(h:wt (fsQ slots) F≤1):degreeOf 2 F≤1:=by
 apply degreeOf_le_iff.mpr
 intro d hd
 exact(Nat.le_add_left _ _).trans ((Finset.le_sup (f:=fsQ slots) hd).trans h)
theorem rqH(h:wt (fsQ slots) F≤1)(hp:pderiv 2 F=0):
  degreeOf 2 F=0:=by
 by_contra hn
 have ht:=top h
 have hz:degreeOf 2 F=1:=by omega
 suffices hne:pderiv 2 F≠0 from hne hp
 apply pderiv_ne_zero_of_natCast_ne_zero
 rw[hz]
 norm_num
theorem rql(h:wt (fsQ slots) F≤1)(hp:degreeOf 2 F=0):
  wt (fsP slots) F≤1:=by
 refine Finset.sup_le fun d hd=> ?_
 have hj:=(Finset.le_sup (f:=fsQ slots) hd).trans h
 have hk:=degreeOf_le_iff.mp hp.le d hd
 change d 0+d 1+d 2≤1 at hj
 change d 1+2*d 2≤1
 omega
/-- This minor eliminates the only occurrence of the second jet coordinate. -/
def minor(F H:R):=pderiv 2 F*H-pderiv 2 H*F
theorem rpV(h:wt (fsQ slots) F≤1)(h':wt (fsQ slots) H≤1):
  wt (fsQ slots) (minor F H)≤1:=by
 apply(difference _ _ _).trans
 apply max_le
 · refine(product (bcs slots) _ _).trans ?_
   rwa[rp6 h,zero_add]
 · refine(product (bcs slots) _ _).trans ?_
   rwa[rp6 h',zero_add]
theorem rqc(h:wt (fsQ slots) F≤1)(h':wt (fsQ slots) H≤1):
  degreeOf 2 (minor F H)=0:=by
 apply rqH (rpV h h')
 have aux (G:R) (hg:wt (fsQ slots) G≤1):pderiv 2 (pderiv 2 G)=0:=by
  apply pderiv_eq_zero_of_notMem_vars
  intro hu
  apply mem_vars_iff_degreeOf_ne_zero.mp hu
  apply Nat.eq_zero_of_le_zero
  apply degreeOf_le_iff.mpr
  intro d hd
  exact(Nat.le_add_left _ _).trans ((Finset.le_sup (f:=fsQ slots) hd).trans (rp6 hg).le)
 rw[minor,map_sub,pderiv_mul,pderiv_mul,aux F h,aux H h']
 ring
theorem rqe(hf:Prime F)(h₂:pderiv 2 F≠0)(hi:pderiv i F≠0):
  minor F (pderiv i F)≠0:=by
 intro he
 have hh:F∣pderiv 2 F*pderiv i F:=by
  rw[sub_eq_zero.mp he]
  exact dvd_mul_left ..
 rcases hf.dvd_or_dvd hh with ha|ha
 · exact(kfc h₂).not_ge (totalDegree_le_of_dvd_of_isDomain ha h₂)
 · exact(kfc hi).not_ge (totalDegree_le_of_dvd_of_isDomain ha hi)
theorem reD(F:R)(i:Fin 5)(j:Fin 2):
  wt (fsT slots j) (minor F (pderiv i F))≤2*wt (fsT slots j) F:=by
 rw[two_mul]
 have hw:=fy8 slots j
 apply(difference _ _ _).trans
 apply max_le
 · exact(product hw _ _).trans (Nat.add_le_add (rpU hw ..) (rpU hw ..))
 · exact(product hw _ _).trans
    (Nat.add_le_add ((rpU hw ..).trans (rpU hw ..)) le_rfl)
theorem rqd{P:Ideal R}(hf:F∈P)(hg:H∈P):minor F H∈P:=
 P.sub_mem (P.mul_mem_left _ hg) (P.mul_mem_left _ hf)
end ahk.Geo.rek
end
/- AtlasLensControl71 -/
noncomputable section
namespace ahk.Geo
set_option backward.isDefEq.respectTransparency false
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open ahk.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:aeP μ}
variable{k l:ℕ}
local notation "unitC" => baw.avW.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
variable{τ ι ν:Type} [Fintype τ][Fintype ι][Fintype ν]
variable{Q:aeH}
open rek
namespace Lens
variable(l₀:Lens τ ι ν)
/-- The part of the magnitude contributed by the parameter exponents is
subadditive on the eliminated minor. -/
def ap0:Prop:=
 ∀f:R, ∀i:Fin 5,
  l₀.h4x (minor f (pderiv i f))≤l₀.coeff*intrinsic (minor f (pderiv i f)) +
   2*(l₀.h4x f-l₀.coeff*intrinsic f)
theorem rpL:kEv.ap0:=by
 intro f i
 change intrinsic _≤1*intrinsic _+2*(intrinsic f-1*intrinsic f)
 simp
theorem rqi(p:hEU):p.lens.ap0:=by
 intro f i
 let j:=p.o (.inl 0)
 let C₀:ℚ:=4*((adu p.o aEO 0:ℚ)+1)
 have hd:(wt (fsT slots j) (minor f (pderiv i f)):ℚ)≤2*(wt (fsT slots j) f:ℚ):=
  by exact_mod_cast reD f i j
 have hs:0<C₀:=by unfold C₀;positivity
 change p.rate _≤3/4*intrinsic _+2*(p.rate f-3/4*intrinsic f)
 unfold hEU.rate
 rw[add_sub_cancel_left]
 apply add_le_add_right
 rw[←mul_div_assoc]
 apply div_le_div_of_nonneg_right _ hs.le
 linarith only[hd]
theorem h4t(h₂:degreeOf 2 F≠0)(hsmall:intrinsic F<(109/100)*h4z):
  wt (fsQ slots) F≤1:=by
 have h₂':=Nat.pos_of_ne_zero h₂
 have hh:2≤wt (fsP slots) F:=by
  obtain⟨d,hd,he⟩:=Finset.exists_mem_eq_sup F.support
   (show F.support.Nonempty from by
    by_contra h
    rw[Finset.not_nonempty_iff_eq_empty] at h
    simp[MvPolynomial.degreeOf_eq_sup,h] at h₂) (fun d=>d 2)
  rw[MvPolynomial.degreeOf_eq_sup,he] at h₂'
  refine le_trans ?_ (Finset.le_sup (f:=fsP slots) hd)
  change 2≤d 1+2*d 2
  omega
 by_contra! he
 have h₁:(2:ℚ)≤wt (fsQ slots) F:=by exact_mod_cast Nat.succ_le_of_lt he
 have h₃:(2:ℚ)≤wt (fsP slots) F:=by exact_mod_cast hh
 rw[intrinsic,owe,pvw,h4z,Dual.V] at hsmall
 linarith only[h₁,h₃,hsmall]
theorem eliminated(ht:l₀.ap0)(h₂:degreeOf 2 F≠0)
  (hs:l₀.h4x F<109/100*(l₀.coeff*h4z))
  (i:Fin 5):l₀.h4x (minor F (pderiv i F))<l₀.coeff*3:=by
 have hd:intrinsic F<109/100*h4z:=by
  apply lt_of_mul_lt_mul_left _ l₀.positive.le
  linarith only[l₀.rel F,hs]
 have hj:=h4t h₂ hd
 have hx:=(rpU (bcs slots) F i).trans hj
 let H:=minor F (pderiv i F)
 have hs₁:(wt (fsQ slots) H:ℚ)≤1:=by exact_mod_cast rpV hj hx
 have hs₂:(wt (fsP slots) H:ℚ)≤1:=by
  exact_mod_cast rql (rpV hj hx) (rqc hj hx)
 have hc:intrinsic H≤9/4:=by
  rw[intrinsic,owe,pvw,Dual.V]
  linarith only[hs₁,hs₂]
 have h₀:=(mul_le_mul_of_nonneg_left
  (show(1:ℚ)≤degreeOf 2 F from by exact_mod_cast Nat.pos_of_ne_zero h₂)
  (show(0:ℚ)≤h4z by unfold h4z;norm_num)).trans (h4s F)
 have hh:=mul_le_mul_of_nonneg_left h₀ l₀.positive.le
 have hb:=mul_le_mul_of_nonneg_left hc l₀.positive.le
 have hv:=ht F i
 unfold h4z at hs hh
 unfold H at hb
 linarith only[hh,hb,hv,hs,l₀.positive]
theorem simple(ht:l₀.ap0)(hQ:l₀.coeff*3≤Q.Y)
  (h:l₀.h4A Q P)(q:bbV N G C)(hp:Parent P axis)
  (hf:Prime F)(hb:baF F)(hm:¬ Fixed F)
  (hs:l₀.h4x F<109/100*(l₀.coeff*h4z)):van N P F≤C:=by
 by_contra! hv
 have hF:=(bcj N hp.prime hf.ne_zero).mp ((Nat.zero_le _).trans_lt hv)
 obtain⟨i,hi,hw⟩:=rqf q hb hm
 have hH:=(bcj N hp.prime hi).mp
  ((Nat.sub_pos_of_lt (hw.trans_lt hv)).trans_le (rqB N hp.prime hf.ne_zero hi))
 obtain⟨f,d,hf',hl⟩:=h
 by_cases h₂:degreeOf 2 F=0
 · have hg:=(hf'.test F h₂).mp hF
   have hd:=(hf'.test _ (Nat.eq_zero_of_le_zero ((bb0 2 i F).trans h₂.le))).mp hH
   have hh:=((hf.irreducible.dvd_iff.mp hg).resolve_left hf'.irreducible.not_isUnit).dvd.trans hd
   exact(kfc hi).not_ge (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hh hi)
 have ad3:=l₀.eliminated ht h₂ hs i
 have hjet:wt (fsQ slots) F≤1:=by
  apply h4t h₂
  apply lt_of_mul_lt_mul_left _ l₀.positive.le
  linarith only[l₀.rel F,hs]
 have hdeg:=rqc hjet ((rpU (bcs slots) F i).trans hjet)
 have hdiv:=(hf'.test _ hdeg).mp (rqd hF hH)
 exact(ad3.trans_le hQ).not_ge (hl.trans (l₀.dvd hdiv (rqe hf (rqx hb h₂) hi)))
theorem rpI(hm:l₀.Compatible Q E)(h:l₀.h4A Q P)
  (q:bbV N G C)(hp:Parent P true)(hf:Prime F)(hs:baF F):
  (van N P F:ℚ)/C≤l₀.h4x F/Q.Y ∧
   (l₀.h4x F/Q.Y<2→(van N P F:ℚ)/C≤1):=by
 by_cases ht:F∈P
 · have hc:=l₀.floor hm h hf.ne_zero ht
   obtain⟨f,d,hf',_⟩:=h
   obtain⟨i,hi⟩:=bb2 hs hf
   have hd:bb5.card=dim P:=by rw[hp.size];decide
   have hu:=Polar.bound (p:=bb9) hp.prime (q.solves hp.prime hp.asH)
    hd q.aCv hf hi hf'.polar hf'.free hf'.prime.not_isUnit (bcc hs 2)
   have hb:(van N P F:ℚ)/C≤((max (degreeOf 2 F) 1:ℕ):ℚ):=by
    apply(div_le_iff₀ (Nat.cast_pos.mpr q.pos)).mpr
    rw[mul_comm]
    exact_mod_cast hu
   refine⟨hb.trans ?_,?_⟩
   · rw[le_div_iff₀ Q.degree,mul_comm,Nat.cast_max,Nat.cast_one,mul_max_of_nonneg _ _ Q.degree.le,mul_one]
     exact max_le hc.2 hc.1
   intro hsmall
   have hd₂:(degreeOf 2 F:ℚ)<2:=by
    apply lt_of_mul_lt_mul_left _ Q.degree.le
    linarith only[hc.2,(div_lt_iff₀ Q.degree).mp hsmall]
   have hd₁:degreeOf 2 F<2:=by exact_mod_cast hd₂
   exact hb.trans (by exact_mod_cast (show max (degreeOf 2 F) 1≤1 by omega))
 rw[Nat.eq_zero_of_not_pos (mt (bcj N hp.prime hf.ne_zero).mp ht),Nat.cast_zero,zero_div]
 exact⟨div_nonneg (l₀.kut _) Q.degree.le,fun _=>zero_le_one⟩
theorem rpJ(hm:l₀.Compatible Q E)(h:l₀.h4A Q P)
  (q:bbV N G C)(hp:Parent P true)(hf:Prime F)(hs:baF F):
  Gap.rpC Q.Y (109/100*(l₀.coeff*h4z)/Q.Y) (l₀.h4x F)
   ((van N P F:ℚ)/C):=by
 refine⟨l₀.rpI hm h q hp hf hs,?_⟩
 intro hcut
 have hY:=Q.degree
 have hc:0<l₀.coeff*h4z:=hY.trans_le hm.threshold
 have hu₀:l₀.coeff*h4z≤l₀.h4x F:=by
  have hm':=(div_le_div_iff_of_pos_right hY).mp hcut
  linarith only[hc,hm']
 rw[show Gap.top Q.Y (109/100*(l₀.coeff*h4z)/Q.Y)=l₀.coeff*h4z by
  unfold Gap.top;field_simp<;>ring]
 have hmul:l₀.coeff*h4z*degreeOf 2 F≤l₀.h4x F:=by
  rw[mul_assoc]
  exact(mul_le_mul_of_nonneg_left (h4s F) l₀.positive.le).trans (l₀.rel F)
 obtain⟨f,d,hf',_⟩:=h
 obtain⟨i,hi⟩:=bb2 hs hf
 have hd:bb5.card=dim P:=by rw[hp.size];decide
 have hu:=Polar.bound (p:=bb9) hp.prime (q.solves hp.prime hp.asH)
  hd q.aCv hf hi hf'.polar hf'.free hf'.prime.not_isUnit (bcc hs 2)
 have hb:(van N P F:ℚ)/C≤((max (degreeOf 2 F) 1:ℕ):ℚ):=by
  apply(div_le_iff₀ (Nat.cast_pos.mpr q.pos)).mpr
  rw[mul_comm]
  exact_mod_cast hu
 refine⟨hb.trans ?_,?_⟩
 · rw[le_div_iff₀ hc,mul_comm,Nat.cast_max,Nat.cast_one,mul_max_of_nonneg _ _ hc.le,mul_one]
   exact max_le hmul hu₀
 intro hsmall
 have hd₂:(degreeOf 2 F:ℚ)<2:=by
  apply lt_of_mul_lt_mul_left _ hc.le
  linarith only[hmul,(div_lt_iff₀ hc).mp hsmall]
 have hd₁:degreeOf 2 F<2:=by exact_mod_cast hd₂
 exact hb.trans (by exact_mod_cast (show max (degreeOf 2 F) 1≤1 by omega))
end Lens
end ahk.Geo
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Finset
namespace ahk
def rea(d:ℕ)(R v z a T:ℚ):Prop:=
 ∃L:ℕ→ℚ,L 0=R∧L 672=0 ∧
  ∀i<672,L i≤L (i+1)∨ ∃x y:ℚ,
   0<x∧x≤(1-(i:ℚ)/672)∧0≤y ∧
   L i≤L (i+1)+(d:ℚ)*(103/69200)*(x*y^(d-2)) ∧
   (max 0 (v-z-a*((1-(i:ℚ)/672)-x)))^2≤T^2*x*(x-y)
def rpE(d:ℕ)(a T c:ℚ):Prop:=
 0<c∧ ∀x y g:ℚ,0<x→0≤y→0≤g→ g^2≤x*(x-y) →
  (c^(d-1))*(x*y^(d-2))≤(a*x-T*g)^(d-1)∧0≤a*x-T*g
end ahk
section
namespace ahk.rea
variable{d:ℕ}{a T c D R v z r:ℚ}
private theorem rqm(hd:rpB d){w δ:ℚ}(hw:0≤w)(hδ:0≤δ):
  w^d+(d:ℚ)*δ*w^(d-1)≤(w+δ)^d:=by
 rcases hd with rfl|rfl
 · norm_num
   linarith only[show 0≤3*w*δ^2+δ^3 by positivity]
 · norm_num
   linarith only[show 0≤6*w^2*δ^2+4*w*δ^3+δ^4 by positivity]
private theorem rqb(hc:rpE d a T c)(hT:0<T){x y t:ℚ}
  (hx:0<x)(hy:0≤y)
  (hp:(max 0 (v-z-a*(t-x)))^2≤T^2*x*(x-y)):
  0≤a*t-(v-z)∧c^(d-1)*(x*y^(d-2))≤(a*t-(v-z))^(d-1):=by
 let g:=(max 0 (v-z-a*(t-x)))/T
 have hg:0≤g:=div_nonneg (le_max_left ..) hT.le
 have hsq:g^2≤x*(x-y):=by
  rw[show g=max 0 (v-z-a*(t-x))/T from rfl,div_pow]
  apply(div_le_iff₀ (sq_pos_of_pos hT)).mpr
  linarith only[hp]
 obtain⟨hb,hn⟩:=hc.2 x y g hx hy hg hsq
 have hu:a*x-T*g≤a*t-(v-z):=by
  rw[show T*g=max 0 (v-z-a*(t-x)) from mul_div_cancel₀ _ hT.ne']
  linarith only[le_max_right (0:ℚ) (v-z-a*(t-x))]
 exact⟨hn.trans hu,hb.trans (pow_le_pow_left₀ hn hu _)⟩
private theorem bmE(h:rea d R v z a T)(hd:rpB d)
  (ha:0<a)(hT:0<T)(hc:rpE d a T c):
  a*c^(d-1)*R≤(672*103/69200:ℚ)*(max 0 ((673/672)*a-(v-z)))^d:=by
 obtain⟨L,h₀,h₁,hstep⟩:=h
 let t (i:ℕ):ℚ:=1-(i:ℚ)/672
 let u (i:ℕ):=max 0 (a*t i-(v-z)+a/672)
 have hpos:0<a*c^(d-1):=mul_pos ha (pow_pos hc.1 _)
 have next (i:ℕ):u (i+1)=max 0 (a*t i-(v-z)):=by
  unfold u t
  congr 1
  push_cast
  ring
 have bound (i:ℕ) (hi:i≤672):
   a*c^(d-1)*L i≤(672*103/69200:ℚ)*(u i)^d:=by
  induction hi using Nat.decreasingInduction with
  | self=>
   rw[h₁,mul_zero]
   exact mul_nonneg (by norm_num) (pow_nonneg (le_max_left ..) _)
  | of_succ i hi ih=>
   rw[next] at ih
   rcases hstep i hi with hl|⟨x,y,hx,_,hy,hl,hp⟩
   · refine(mul_le_mul_of_nonneg_left hl hpos.le).trans (ih.trans ?_)
     apply mul_le_mul_of_nonneg_left _ (by norm_num)
     exact pow_le_pow_left₀ (le_max_left ..)
      (max_le_max le_rfl (le_add_of_nonneg_right (by positivity))) _
   obtain⟨hw,hb⟩:=rqb (t:=t i) hc hT hx hy hp
   rw[max_eq_right hw] at ih
   unfold u
   rw[max_eq_right (add_nonneg hw (show 0≤a/672 by positivity))]
   have h₁:=mul_le_mul_of_nonneg_left hl hpos.le
   have h₂:=mul_le_mul_of_nonneg_left hb (show 0≤a*(d:ℚ) by positivity)
   have h₃:=rqm hd hw (show 0≤a/672 by positivity)
   linarith only[ih,h₁,h₂,h₃]
 have hu:u 0=max 0 ((673/672)*a-(v-z)):=by
  unfold u t
  congr 1
  push_cast
  ring
 have hfin:=bound 0 (by decide)
 rwa[h₀,hu] at hfin
theorem height_le(h:rea d R v z a T)(hd:rpB d)
  (ha:0<a)(hT:0<T)(hD:0≤D)(hc:rpE d a T c)
  (fit:(672*103/69200:ℚ)*D^d≤a*c^(d-1))(hr:0≤r)
  (ht:r^d≤R)(hR:0<R):v≤z+(673/672)*a-D*r:=by
 have n:d≠0:=by rcases hd with rfl|rfl<;>decide
 have b:=bmE h hd ha hT hc
 have hu:0<(673/672)*a-(v-z):=by
  by_contra! h'
  rw[max_eq_left h',zero_pow n,mul_zero] at b
  exact(not_lt_of_ge b) (mul_pos (mul_pos ha (pow_pos hc.1 _)) hR)
 rw[max_eq_right hu.le] at b
 have hv:D*r≤(673/672)*a-(v-z):=by
  apply le_of_pow_le_pow_left₀ n hu.le
  apply le_of_mul_le_mul_left _ (show(0:ℚ)<672*103/69200 by norm_num)
  rw[mul_pow,←mul_assoc]
  exact(mul_le_mul fit ht (pow_nonneg hr _) (mul_pos ha (pow_pos hc.1 _)).le).trans b
 linarith only[hv]
theorem height(h:rea d R v z a T)(hd:rpB d)
  (ha:0<a)(hT:0<T)(hD:0≤D)(hc:rpE d a T c)
  (fit:(672*103/69200:ℚ)*D^d≤a*c^(d-1))(hr:0≤r)
  (ht:r^d<R):v≤z+(673/672)*a-D*r:=
 h.height_le hd ha hT hD hc fit hr ht.le ((pow_nonneg hr _).trans_lt ht)
end ahk.rea
end
namespace ahk
structure kC5(P:aeH) (cut:ℚ) (W a T:ℚ):Prop where
 agl:3≤P.E
 weight:0<W
 ahu:0<a
 scale:0<T
 second:P.E*P.V≤T^2*W
 agu:Gap.aeQ P.E (W/(P.V*P.Y^2)) (a*P.Y) cut ∨
  Gap.rpz P.E (W/(P.V*P.Y^2)) (a*P.Y) cut P.aaK ∨
  Gap.Tilt P.E W P.V a P.Y cut P.aaK
 fixed:rpG P.C P.L P.A P.f W a
namespace aeH
variable{ι κ:Type*}
def rpF(P:aeH)(cut:ℚ)(I:Finset ι)(weight N order:ι→ℚ)(y:ℚ):Prop:=
 (0≤y∧ ∀i∈I,order i≤0) ∨
 (∃cost,Gap.a4v I weight order cost P.E P.V y P.Y cut ∧
  (y/P.Y<P.aaK→y/P.Y<cut→(∑i∈I,weight i*order i)≤2*P.E*P.V*P.Y*y)) ∨
 (∃J⊆I, ∃D:ℚ,0≤D ∧
  (D<P.L→(∑i∈J,N i)≤P.A*D^3) ∧
  P.E*D≤P.C*y∧(∑i∈I,weight i*order i)≤P.E * ∑i∈J,weight i)
def ree(κ:Type*)(P:aeH)(cut r₁ r₂:ℚ)(I:Finset ι)(weight t N:ι→ℚ)(R v:ℚ):Prop:=
 Profile P.dim R r₁ r₂ ∧
 ∃(K:Finset κ) (mult y:κ→ℚ) (order:κ→ι→ℚ),
  (∀j∈K,0≤ mult j∧P.rpF cut I weight N (order j) (y j)) ∧
  (∑j∈K,mult j*y j)≤1-r₁ ∧
  (∑i∈I,weight i*(max 0 (v-t i - ∑j∈K,mult j*order j i))^2)
   ≤ P.E*P.V*(r₁^2-r₂)
def rpD(ρ:ℚ)(κ:Type*)(P:aeH)(cut r₁ r₂:ℚ)(I:Finset ι)(weight t N:ι→ℚ)(R v:ℚ):Prop:=
 Profile P.dim R r₁ r₂∧r₁≤ρ ∧
 ∃(K:Finset κ) (mult y:κ→ℚ) (order:κ→ι→ℚ),
  (∀j∈K,0≤ mult j∧P.rpF cut I weight N (order j) (y j)) ∧
  (∑j∈K,mult j*y j)≤ρ-r₁ ∧
  (∑i∈I,weight i*(max 0 (v-t i - ∑j∈K,mult j*order j i))^2)
   ≤ P.E*P.V*(r₁^2-r₂)
variable{cut r₁ r₂:ℚ}{P:aeH}{I:Finset ι}{weight t N order:ι→ℚ}{y W a T:ℚ}
theorem rpF.bound(F:P.rpF cut I weight N order y)(H:kC5 P cut W a T)
  (hw:∀i∈I,0≤weight i)(hm:W≤ ∑i∈I,weight i)
  (hprice:∀i∈I,P.f*weight i≤N i):
  (∑i∈I,weight i*order i)≤(∑i∈I,weight i)*(a*y):=by
 rcases F with ⟨hy,ho⟩|⟨cost,hc,hcap⟩|⟨J,hJ,D,hD,hc,hd,ho⟩
 · exact(sum_nonpos fun i hi=>mul_nonpos_of_nonneg_of_nonpos (hw i hi) (ho i hi)).trans
    (mul_nonneg (H.weight.le.trans hm) (mul_nonneg H.ahu.le hy))
 · rcases H.agu with old|new|aOD
   · exact hc.bound H.agl P.volume P.degree H.weight hw hm old
   · exact hc.av2 H.agl P.volume P.degree H.weight hw hm new hcap
   · exact hc.aOD H.agl P.volume P.degree H.weight H.ahu hw hm aOD hcap
 · exact H.fixed.group P.constant P.rate H.ahu (by linarith only[P.agl])
    hD H.weight hm hw hJ (fun i hi=>hprice i (hJ hi)) hc hd ho
theorem rqy{K:Finset κ}{mult deg:κ→ℚ}{ord:κ→ι→ℚ}
  {x:ℚ}(H:kC5 P cut W a T)
  (hw:∀i∈I,0≤weight i)(hm:W≤ ∑i∈I,weight i)
  (hprice:∀i∈I,P.f*weight i≤N i)
  (hfactor:∀j∈K,0≤ mult j∧P.rpF cut I weight N (ord j) (deg j))
  (hdegree:(∑j∈K,mult j*deg j)≤x):
  (∑i∈I,weight i * ∑j∈K,mult j*ord j i) ≤
   (∑i∈I,weight i)*(a*x):=by
 calc
  _= ∑j∈K,mult j * ∑i∈I,weight i*ord j i:=by
   simp only[mul_sum]
   rw[sum_comm]
   exact sum_congr rfl (fun j _=>sum_congr rfl (fun i _=>by ring))
  _≤ ∑j∈K,mult j*((∑i∈I,weight i)*(a*deg j)):=
   sum_le_sum fun j hj=>mul_le_mul_of_nonneg_left
    ((hfactor j hj).2.bound H hw hm hprice) (hfactor j hj).1
  _=(∑i∈I,weight i)*(a * ∑j∈K,mult j*deg j):=by
   rw[mul_sum K,mul_sum K]
   exact sum_congr rfl (fun j _=>by ring)
  _≤_:=mul_le_mul_of_nonneg_left
   (mul_le_mul_of_nonneg_left hdegree H.ahu.le) (H.weight.le.trans hm)
theorem ree.agu{R v:ℚ}(F:ree κ P cut r₁ r₂ I weight t N R v)
  (H:kC5 P cut W a T)
  (hw:∀i∈I,0≤weight i)(hm:W≤ ∑i∈I,weight i)
  (hprice:∀i∈I,P.f*weight i≤N i):
  (max 0 (v-mean I weight t-a*(1-r₁)))^2≤T^2*(r₁^2-r₂):=by
 obtain⟨hp,K,mult,deg,ord,hfactor,hdegree,hbill⟩:=F
 let ajE:=fun i=> ∑j∈K,mult j*ord j i
 let z:=mean I weight t+a*(1-r₁)
 have hM:=H.weight.trans_le hm
 have hStatic:=rqy H hw hm hprice hfactor hdegree
 have hz:(∑i∈I,weight i*(t i+ajE i))≤(∑i∈I,weight i)*z:=by
  unfold z
  simp only[mul_add,sum_add_distrib,bbH hM]
  exact add_le_add_right hStatic _
 have hJ:=kCR (v:=v) (d:=v) le_rfl hw hz
 simp only[←sq, ←sub_sub,ajE] at hJ
 have ht:=hp.pos
 have ad3:=hJ.trans hbill
 have hT:=H.second.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
 have hT':=mul_le_mul_of_nonneg_right hT (sub_nonneg.mpr hp.kCz)
 apply le_of_mul_le_mul_left _ hM
 unfold z at ad3
 rw[←sub_sub] at ad3
 exact(ad3.trans hT').trans_eq (by ring)
theorem rpD.agu{ρ:ℚ}{R v:ℚ}(F:rpD ρ κ P cut r₁ r₂ I weight t N R v)
  (H:kC5 P cut W a T)
  (hw:∀i∈I,0≤weight i)(hm:W≤ ∑i∈I,weight i)
  (hprice:∀i∈I,P.f*weight i≤N i):
  (max 0 (v-mean I weight t-a*(ρ-r₁)))^2≤T^2*(r₁^2-r₂):=by
 obtain⟨hp,_,K,mult,deg,ord,hfactor,hdegree,hbill⟩:=F
 let ajE:=fun i=> ∑j∈K,mult j*ord j i
 let z:=mean I weight t+a*(ρ-r₁)
 have hM:=H.weight.trans_le hm
 have hStatic:=rqy H hw hm hprice hfactor hdegree
 have hz:(∑i∈I,weight i*(t i+ajE i))≤(∑i∈I,weight i)*z:=by
  unfold z
  simp only[mul_add,sum_add_distrib,bbH hM]
  exact add_le_add_right hStatic _
 have hJ:=kCR (v:=v) (d:=v) le_rfl hw hz
 simp only[←sq, ←sub_sub,ajE] at hJ
 have ht:=hp.pos
 have ad3:=hJ.trans hbill
 have hT:=H.second.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
 have hT':=mul_le_mul_of_nonneg_right hT (sub_nonneg.mpr hp.kCz)
 apply le_of_mul_le_mul_left _ hM
 unfold z at ad3
 rw[←sub_sub] at ad3
 exact(ad3.trans hT').trans_eq (by ring)
end aeH
end ahk
end
noncomputable section
namespace baw.baA
section
open Finset ahk
open scoped Classical
variable{ι:Type}{U:Finset ι}{W b cost a val:ι→ℚ}
variable {G V D C y H «Y» : ℚ}
theorem rp1{cut:ℚ}(hG:0<G)(hV:0<V)(hD:0<D)(hC:0<C)
  (hv:∀i∈U,charge G V D C (W i)*b i≤val i)
  (ha:∀i∈U,0≤a i)
  (ht:D*(∑i∈U,a i*val i)≤y^2)
  (hd : «Y» ≤ normalized y D)
  (hq:∀i∈U,cost i*(cost i-C)≤a i*b i)
  (low : normalized y D / «Y» < cut → ∀ i ∈ U, cost i / C ≤ 1)
  (hl : ∀ i ∈ U, Gap.rpC «Y» cut (normalized y D) (cost i / C) ∨
   (G*C)*(cost i-C)≤a i*b i):
  Gap.a4v U W (fun i=>cost i/C) (fun i=>a i*b i/C^2)
   G V (normalized y D) «Y» cut := by
 refine⟨hd,?_,low,?_,rpT hG hV hD hC hv ha ht⟩
 · intro i hi
   rw[le_div_iff₀ (sq_pos_of_pos hC)]
   refine(le_of_eq ?_).trans (hq i hi)
   field_simp
 · intro i hi
   exact(hl i hi).imp_right fun h=>(le_div_iff₀ (sq_pos_of_pos hC)).mpr
    ((le_of_eq (by field_simp)).trans h)
end
section
open Finset MvPolynomial abk.Geometry
open scoped Classical
variable{σ K L τ F:Type} [Field K][Field L][Algebra K L][Field F][Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable{w:σ→ℕ}{s t:ℕ}
variable{f g:MvPolynomial σ K}{x y:MvPolynomial τ F}
variable{I:Ideal (MvPolynomial σ K)}{J:Ideal (MvPolynomial τ F)}
variable{δ:MvPolynomial σ K →ₐ[K] L}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{ρ:MvPolynomial σ K →+* MvPolynomial σ L}
variable[Fintype σ]{N:Net K σ}
variable{n b r:ℕ}
variable{c p:ℕ}{u:Finset σ}
variable[Fintype τ][Infinite F]{κ:Type} [Fintype κ]
variable{E:(Fin 3 ⊕ κ) ≃ τ}{D:Submodule F (MvPolynomial τ F)}
variable{ι:Type}{U:Finset ι}{J':ι→Ideal (MvPolynomial τ F)}
variable {m : ι → ℕ} {W «Z» count : ι → ℚ} {C : ℕ} {P : ahk.aeH}
variable{d:ℕ→ℕ}{R v:ℚ}{lim:κ→ℕ}
variable{cut:ℚ}
theorem kCq.rqg(p:ℕ)[IsAlgClosed K][Fact p.Prime][CharP K p]
  (h:kCq N π J' U P n C D (d 0) W m)
  {V₀:Submodule K A}(q:aCN D (enlarge (fyZ F π V₀)) ⊥ (n+2) d)(hi:kCm D n)
  (hd:Fintype.card σ=n+2+r)
  (hc:∀i∈U,dim ((J' i).comap π)=n+r)
  {j:σ}(hf:f≠0)(hf':pderiv j f≠0)(hw:N.w j=C)
  (hy:NZ (Ideal.span {π f}) (π (pderiv j f)))
  (hx:π (pderiv j f)∈aDf E (π f))
  (hz:P.Y≤rate E D n (d 0) (π f))
  (low:rate E D n (d 0) (π f)/P.Y<cut→ ∀i∈U,orders N π J' C f i≤1)
  (cap:rate E D n (d 0) (π f)/P.Y<P.aaK→ rate E D n (d 0) (π f)/P.Y<cut →
   (∑i∈U,W i*orders N π J' C f i)≤2*P.E*P.V*P.Y*rate E D n (d 0) (π f))
  (hl:∀i∈U,ahk.Gap.rpC P.Y cut (rate E D n (d 0) (π f)) (orders N π J' C f i) ∨
   (rpH N π (J' i) C∧(m i:ℚ)=P.E*C*C)):
  P.rpF cut U W count (orders N π J' C f) (rate E D n (d 0) (π f)):=by
 let B₀:=aDf E (π f)
 have hB:amg B₀:=fyP E _
 obtain⟨S,hS,hs⟩:=bnP q.good hB q.dim_le
  ((map_ne_zero_iff π h.direct.1).mpr hf) hy (rpZ E _) hx
 have hm:=hi _ hB
 have hv:=q.fyK.2
 rw[deg,q.fyK.1] at hv
 rw[hv] at hm
 have hD:(0:ℚ)<d 0:=Nat.cast_pos.mpr (q.positive _ (Nat.zero_le _))
 have h₁:(d 0:ℚ)*(∑i∈U,agW S (J' i)*deg (J' i) D) ≤
   agx E D (n+1) (π f)^2:=
  (mul_le_mul_of_nonneg_left ((rpR q.good h.distinct).trans hs) hD.le).trans hm
 refine Or.inr (Or.inl ⟨_,rp1
  (cost:=fun i=>van N ((J' i).comap π) f)
  (b:=fun i=>m i) (a:=fun i=>agW S (J' i)) (val:=fun i=>deg (J' i) D)
  (lt_trans zero_lt_one P.agl) P.volume hD (Nat.cast_pos.mpr h.positive)
  h.weight (fun i _=>rpS _ _) h₁ hz ?_ low ?_,cap⟩)
 · intro i hq
   have ht:=(h.fAl i).pair h.direct (h.dim_eq _ hq) q.dim_le hS hf hf' hy
   rw[hw] at ht
   exact dOR ht
 · intro i hq
   rcases hl i hq with ha|⟨⟨g,hg,k,hk,hk'⟩,he⟩
   · exact Or.inl ha
   right
   have hh:=rqa (N:=N) (r:=r) p h.direct (h.fAl i).prime
    (h.dim_eq i hq) q.dim_le hS hf hf' hy hg hk' (hk.trans hw.symm)
    (by rw[hc i hq,hd];omega) (by rw[hc i hq,h.dim_eq i hq])
   rw[hw] at hh
   rw[he]
   have hE:=P.agl
   refine(mul_le_mul_of_nonneg_left hh (mul_nonneg (zero_le_one.trans hE.le) (Nat.cast_nonneg _))).trans_eq ?_
   ring
theorem rp8(p:fyv E lim (fyZ F π (N.V t)) (n+2) R d)
  (hh:kCq N π J' U P n C (fy4 E F lim) (d 0) W m)
  (hr:0<R)(ht:t≤N.T)(hv:v≤t/((C:ℚ)*88024))
  (hz : ∀ i ∈ U, (N.top ((J' i).comap π):ℚ)/((C:ℚ)*88024) ≤ «Z» i)
  (hf:∀f:A,Prime f→(∀x∈enlarge (fyZ F π (N.V t)),π f∣x) →
   P.rpF cut U W count (orders N π J' C f) (rate E (fy4 E F lim) n (d 0) (π f))):
  P.ree ℕ cut (ratio d 1) (ratio d 2) U W «Z» count R v := by
 let D:=fy4 E F lim
 have hD:amg D:=p.d3a.good
 have hd:=p.d3a.dim_le
 have h₀:(0:ℚ)<d 0:=Nat.cast_pos.mpr (p.d3a.positive 0 (by omega))
 have hc:(0:ℚ)<C:=Nat.cast_pos.mpr hh.positive
 have hg:0<P.E:=lt_trans zero_lt_one P.agl
 have hV:=P.volume
 have hi:kCm D n:=p.second
 obtain⟨x,hx,hdiv,hprice,S,hS,hfee⟩:=separated E (m:=14448) (D:=88024) (by decide)
  p.d3a p.pos p.sub hi
 obtain⟨g,y,hg',he,hy⟩:=hh.direct.clear hx
 obtain⟨k,q,hq,hm,ho⟩:=kCE E N hh.direct hD hd hg'
 refine⟨p.gbX hh.size hr,range k,fun _=>1/88024,
  fun i=>rate E D n (d 0) (π (q i)),fun i=>orders N π J' C (q i),?_,?_,?_⟩
 · intro i h
   obtain⟨hq₁,hq₂⟩:=hq i (mem_range.mp h)
   exact⟨by norm_num,hf _ hq₁ (fun a ha=>(map_dvd π hq₂).trans (hy.trans (hdiv a ha)))⟩
 · have h:=hm.trans (kCJ E hD hd hx hy)
   exact kCK (q:=fun i=>agx E D (n+1) (π (q i))) h₀
    ((add_le_add h le_rfl).trans hprice)
 · have h:=kCF hD hh.dim_eq hh.distinct hh.fAl
    (fun i h=>kCs hg hV h₀ hc (hh.nonneg i h)) hh.weight hS ht hg' he
   exact kCN hg hV h₀ hc hh.nonneg
    (fun i h=>kCy hc (ho ((J' i).comap π)) hv (hz i h))
    (fun _ _=>le_max_left _ _) h hfee
private theorem rqu{V₀:Submodule F B}
  (p:fyv E lim V₀ (n+2) R d)
  (hd:P.dim=n+2)(h:0<R):ahk.Profile P.dim R (ratio d 1) (ratio d 2):=by
 rw[hd]
 have he:=P.good
 unfold ahk.rpB at he
 rcases he with he|he
 · have hn:n=1:=by omega
   subst n
   exact p.three.gbX h
 · have hn:n=2:=by omega
   subst n
   exact p.four.gbX h
set_option maxHeartbeats 5600000 in
theorem rqs{V:Submodule K A}{ρ₀:ℚ}(p:fyv E lim (fyZ F π V) (n+2) R d)
  (hh:kCq N π J' U P n C (fy4 E F lim) (d 0) W m)
  (hr:0<R)(ht:t≤N.T)(hv:v≤t/((C:ℚ)*88024))
  (hz : ∀ i ∈ U, (N.top ((J' i).comap π):ℚ)/((C:ℚ)*88024) ≤ «Z» i)
  (hg₀:g≠0)(hsub:V≤aqm (N.V t) g)
  (hout:∀i∈U,g∉(J' i).comap π)
  (hρ:0≤ρ₀)
  (hfit:∀x∈enlarge (fyZ F π V),
   (wt (fsQ E) x:ℚ)≤ρ₀*88024∧(wt (fsP E) x:ℚ)≤ρ₀*28896 ∧
   ∀i,(wt (fsT E i) x:ℚ)≤ρ₀*((lim i:ℚ)+1))
  (hf:∀f:A,Prime f→(∀x∈enlarge (fyZ F π V),π f∣x) →
   P.rpF cut U W count (orders N π J' C f) (rate E (fy4 E F lim) n (d 0) (π f))):
  P.rpD ρ₀ ℕ cut (ratio d 1) (ratio d 2) U W «Z» count R v := by
 let D:=fy4 E F lim
 have hD:amg D:=p.d3a.good
 have hd:=p.d3a.dim_le
 have h₀:(0:ℚ)<d 0:=Nat.cast_pos.mpr (p.d3a.positive 0 (by omega))
 have hc:(0:ℚ)<C:=Nat.cast_pos.mpr hh.positive
 have hg:0<P.E:=lt_trans zero_lt_one P.agl
 have hV:=P.volume
 have hi:kCm D n:=p.second
 obtain⟨x,hx,hdiv,hprice,S,hS,hfee⟩:=rqw E p.d3a p.pos p.sub hi hρ
  (fun f h=>(hfit f h).1) (fun f h=>(hfit f h).2.1) (fun f h=>(hfit f h).2.2)
 have ht₁:ratio d 1≤ρ₀:=by
  apply(div_le_iff₀ h₀).mpr
  exact(le_add_of_nonneg_left (rqn E hD hd x)).trans hprice
 obtain⟨g,y,hg',he,hy⟩:=hh.direct.clear hx
 obtain⟨k,q,hq,hm,ho⟩:=kCE E N hh.direct hD hd hg'
 refine⟨rqu (P:=P) p hh.size hr,ht₁,range k,fun _=>1/88024,
  fun i=>rate E D n (d 0) (π (q i)),fun i=>orders N π J' C (q i),?_,?_,?_⟩
 · intro i h
   obtain⟨hq₁,hq₂⟩:=hq i (mem_range.mp h)
   exact⟨by norm_num,hf _ hq₁ (fun a ha=>(map_dvd π hq₂).trans (hy.trans (hdiv a ha)))⟩
 · have h:=hm.trans (kCJ E hD hd hx hy)
   exact rqo (q:=fun i=>agx E D (n+1) (π (q i))) h₀
    ((add_le_add h le_rfl).trans hprice)
 · have h:=rqt (V:=V) hD hh.dim_eq hh.distinct hh.fAl
    (fun i h=>kCs hg hV h₀ hc (hh.nonneg i h)) hh.weight hS ht hg' he hg₀ hsub hout
   exact kCN hg hV h₀ hc hh.nonneg
    (fun i h=>kCy hc (ho ((J' i).comap π)) hv (hz i h))
    (fun _ _=>le_max_left _ _) h hfee
end
end baw.baA
end
noncomputable section
namespace ahk.aeH
open Finset
open scoped Classical
variable{ι κ:Type}{I J:Finset ι}{P:aeH}
variable{w N t:ι→ℚ}{x y v R:ℚ}
variable{cut r₁ r₂:ℚ}
theorem rpF.inclusion{a:J→ℚ}
  (h:J⊆I)(hw:∀i∈I,i∉J→w i=0)
  (ha:P.rpF cut J.attach (fun i=>w i) (fun i=>N i) a y):
  P.rpF cut I w N (kCC J a) y:=by
 rcases ha with ⟨hy,hm⟩|⟨f,hf,hcap⟩|⟨S,hS,D,hD,h₁,h₂,h₃⟩
 · left
   refine⟨hy,?_⟩
   intro i hi
   unfold kCC
   split
   next hj=>exact hm ⟨i,hj⟩ (mem_attach ..)
   exact le_rfl
 · right;left
   refine⟨kCC J f,⟨hf.degree,?_,?_,?_,?_⟩,?_⟩
   · intro i hi
     by_cases hj:i∈J
     · simp only[kCC,dif_pos hj];exact hf.aL6 ⟨i,hj⟩ (mem_attach ..)
     simp[kCC,hj]
   · intro hc i hi
     by_cases hj:i∈J
     · simp only[kCC,dif_pos hj];exact hf.low hc ⟨i,hj⟩ (mem_attach ..)
     simp[kCC,hj]
   · intro i hi
     by_cases hj:i∈J
     · simp only[kCC,dif_pos hj];exact hf.alt ⟨i,hj⟩ (mem_attach ..)
     right
     simp only[kCC,dif_neg hj]
     linarith only[P.agl]
   · rw[kCP h hw]
     simp only[kCD];exact hf.rpM
   · intro hg hc
     rw[kCP h hw]
     simp only[kCD];exact hcap hg hc
 right;right
 refine⟨S.image Subtype.val,?_,D,hD,?_,h₂,?_⟩
 · intro i hi
   obtain⟨j,_,rfl⟩:=mem_image.mp hi
   exact h j.property
 · rw[sum_image (fun _ _ _ _ he=>Subtype.ext he)]
   exact h₁
 rw[kCP h hw,sum_image (fun _ _ _ _ he=>Subtype.ext he)]
 simp only[kCD];exact h₃
theorem ree.inclusion(h:J⊆I)(hw:∀i∈I,i∉J→w i=0)
  (ha:P.ree κ cut r₁ r₂ J.attach (fun i=>w i) (fun i=>t i) (fun i=>N i) R v):
  P.ree κ cut r₁ r₂ I w t N R v:=by
 obtain⟨hp,S,m,y,a,hf,hz,hs⟩:=ha
 refine⟨hp,S,m,y,fun j=>kCC J (a j),
  fun j hj=>⟨(hf j hj).1,rpF.inclusion h hw (hf j hj).2⟩,hz,?_⟩
 rw[kCP h hw]
 simp only[kCD]
 exact hs
theorem rpD.inclusion{ρ:ℚ}(h:J⊆I)(hw:∀i∈I,i∉J→w i=0)
  (ha:P.rpD ρ κ cut r₁ r₂ J.attach (fun i=>w i) (fun i=>t i) (fun i=>N i) R v):
  P.rpD ρ κ cut r₁ r₂ I w t N R v:=by
 obtain⟨hp,hρ,S,m,y,a,hf,hz,hs⟩:=ha
 refine⟨hp,hρ,S,m,y,fun j=>kCC J (a j),
  fun j hj=>⟨(hf j hj).1,rpF.inclusion h hw (hf j hj).2⟩,hz,?_⟩
 rw[kCP h hw]
 simp only[kCD]
 exact hs
end ahk.aeH
end
noncomputable section
namespace ahk.Geo
section
set_option backward.isDefEq.respectTransparency false
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open ahk.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:aeP μ}
variable{k l:ℕ}
local notation "unitC" => baw.avW.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
variable{τ ι ν:Type} [Fintype τ][Fintype ι][Fintype ν]
variable{Q:aeH}
namespace Lens
variable(l₀:Lens τ ι ν)
local notation "Fν" => Param Ω ν
local instance:Infinite (Param Ω ν):=Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{j₀:ℕ}{d₀:ℕ→ℕ}
def ahw(Q:aeH):=109/100*(l₀.coeff*h4z)/Q.Y
def hHW(Q:aeH)(U₀:Finset κ)(M:κ→Ideal R)(w:κ→ℚ):Prop:=
 ∀F:R,Prime F→ ¬ Fixed F→ baF F →
  Q.Y≤l₀.h4x F→l₀.h4x F/Q.Y<Q.aaK →
  l₀.h4x F/Q.Y<l₀.ahw Q →
  ∀I⊆U₀,(∀i∈I,F∈M i∧w i≠0) →
  (∑i∈I,w i)≤2*Q.E*Q.V*Q.Y^2
theorem nVb(h:Q.aaK≤1):l₀.hHW Q U₀ M w:=by
 intro F _ _ _ hy hs
 exact((one_le_div Q.degree).mpr hy).not_gt (hs.trans_le h) |>.elim
theorem rqq{I:Finset κ}(hr:l₀.hHW Q U₀ M w)(hi:I⊆U₀):
  l₀.hHW Q I.attach (fun k=>M k) (fun k=>w k):=by
 intro F hf hm hb hy hs hc S _ hS
 have H:S.image Subtype.val⊆U₀:=by
  intro x hx
  obtain⟨j,_,rfl⟩:=mem_image.mp hx
  exact hi j.property
 have HH:=hr F hf hm hb hy hs hc (S.image Subtype.val) H (by
  intro x hx
  obtain⟨j,hj,rfl⟩:=mem_image.mp hx
  exact hS j hj)
 rw[sum_image (fun _ _ _ _ he=>Subtype.ext he)] at HH
 exact HH
theorem rqr(hr:l₀.hHW Q U₀ M w)(hf:Prime F)
  (hm:¬ Fixed F)(hb:baF F)
  (hy:Q.Y≤l₀.h4x F)(hs:l₀.h4x F/Q.Y<Q.aaK)
  (hc:l₀.h4x F/Q.Y<l₀.ahw Q)
  (hp:∀i,Parent (M i) (ax i))(hw:∀i∈U₀,0≤w i)
  (ho:∀i∈U₀,baA.orders N l₀.π (fun i=>l₀.image (M i)) C F i≤1):
  (∑i∈U₀,w i*baA.orders N l₀.π (fun i=>l₀.image (M i)) C F i) ≤
   2*Q.E*Q.V*Q.Y*l₀.h4x F:=by
 classical
 let I:=U₀.filter (fun i=>F∈M i∧w i≠0)
 have hv:=hr F hf hm hb hy hs hc I (filter_subset _ _) (fun i hi=>(mem_filter.mp hi).2)
 have hE:=lt_trans zero_lt_one Q.agl
 have hV:=Q.volume
 have hY:=Q.degree
 refine le_trans (b:=∑i∈I,w i) ?_ (hv.trans ?_)
 · rw[show I=U₀.filter (fun i=>F∈M i∧w i≠0) from rfl,Finset.sum_filter]
   apply sum_le_sum
   intro i hi
   split
   · exact mul_le_of_le_one_right (hw i hi) (ho i hi)
   next h=>
    by_cases hz:w i=0
    · simp[hz]
    have out:F∉M i:=fun ht=>h ⟨ht,hz⟩
    rw[baA.orders,l₀.center (hp i),Nat.eq_zero_of_not_pos
     (mt (bcj N (hp i).prime hf.ne_zero).mp out),Nat.cast_zero,zero_div,mul_zero]
 · rw[sq,←mul_assoc]
   exact mul_le_mul_of_nonneg_left hy (by positivity)
theorem rp2(q:bbV N G C)(hs:kCp G C E)(hm:l₀.Compatible Q E)
  (hp:∀i,Parent (M i) (ax i))(hw:∀i∈U₀,0≤w i)(hc:ido Q U₀ M count)
  (hf:Prime F)(hh:Fixed F)(hb:baF F):
  Q.rpF (l₀.ahw Q) U₀ w count (orders N l₀.π (fun i=>l₀.image (M i)) C F) (l₀.h4x F):=by
 let I:=U₀.filter (fun i=>F∈M i)
 refine Or.inr (Or.inr ⟨I,filter_subset _ _,owe slots F,pvx ..,
  fun ht=>hc F hf hh hb ht I (filter_subset _ _) (fun i h=>(mem_filter.mp h).2),
  l₀.pxA hm F,?_⟩)
 rw[mul_sum,show I=U₀.filter (fun i=>F∈M i) from rfl,Finset.sum_filter]
 apply sum_le_sum
 intro i hi
 rw[baA.orders,l₀.center (hp i)]
 split
 · rw[mul_comm Q.E]
   refine mul_le_mul_of_nonneg_left ?_ (hw i hi)
   rw[hm.agl,div_le_iff₀ (Nat.cast_pos.mpr hs.pos),←hs.ratio]
   exact Nat.cast_le.mpr (hh.bound q hf hb (hp i))
 next he=>
  rw[Nat.eq_zero_of_not_pos (mt (bcj N (hp i).prime hf.ne_zero).mp he),
   Nat.cast_zero,zero_div,mul_zero]
theorem rqk(hthin:l₀.ap0)(hY:l₀.coeff*3≤Q.Y)(q:bbV N G C)(hs:kCp G C E)(hm:l₀.Compatible Q E)
  (p:fyv l₀.u l₀.lim (fyZ Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀)
  (hbox:N.V j₀≤ba8 slots Ω 88021 28892 aEO)
  (hp:∀i,Parent (M i) (ax i))(hl:∀i∈U₀,l₀.h4A Q (M i))
  (hd:kCq N l₀.π (fun i=>l₀.image (M i)) U₀ Q l₀.n C l₀.D (d₀ 0) w
   (fun i=>rqh (ax i) G C))
  (hr:l₀.hHW Q U₀ M w)(hc:ido Q U₀ M count)(hf:Prime F)
  (hdiv:∀f∈enlarge (fyZ Fν l₀.π (N.V j₀)),l₀.π F∣f):
  Q.rpF (l₀.ahw Q) U₀ w count (baA.orders N l₀.π (fun i=>l₀.image (M i)) C F)
   (rate l₀.u l₀.D l₀.n (d₀ 0) (l₀.π F)):=by
 have he:rate l₀.u l₀.D l₀.n (d₀ 0) (l₀.π F)=l₀.h4x F:=by
  rw[l₀.volume_eq p];exact l₀.a5c hf.ne_zero
 by_cases ht:∃i∈U₀,F∈M i
 · obtain⟨i,hi,hh⟩:=ht
   have hu:l₀.π F∈l₀.image (M i):=by
    rw[←Ideal.mem_comap,l₀.center (hp i)]
    exact hh
   obtain⟨g,hg,hg',hg''⟩:=rp4 l₀.e (l₀.rp7 p) hf
    (l₀.prime (hp i)).ne_top hu hdiv
   have hb:baF F:=bb1 hg'' hg' (hbox hg)
   by_cases h:Fixed F
   · rw[he]
     exact l₀.rp2 q hs hm hp hd.nonneg hc hf h hb
   obtain⟨j,hj,hw⟩:=rqf q hb h
   have hy:=rp5 l₀.e hf (l₀.prime (hp i)).ne_top hu hj
   have hdim:Fintype.card (Fin 5)=l₀.n+2+Fintype.card ν:=by
    have:=l₀.add;rw[Fintype.card_fin];omega
   refine hd.rqg (E:=l₀.u) bb9 p.d3a p.second hdim ?_ hf.ne_zero hj hw hy
    (rp3 l₀.e l₀.u j F) ?_ ?_ ?_ ?_
   · intro i' _
     rw[l₀.center (hp i'),(hp i').size,l₀.add]
   · rw[he]
     exact(l₀.floor hm (hl i hi) hf.ne_zero hh).1
   · intro hsml k hk
     rw[he,ahw] at hsml
     rw[baA.orders,l₀.center (hp k),div_le_one (Nat.cast_pos.mpr hs.pos)]
     exact Nat.cast_le.mpr (l₀.simple hthin hY (hl k hk) q (hp k) hf hb h
      ((div_lt_div_iff_of_pos_right Q.degree).mp hsml))
   · intro hg hsml
     rw[he] at hg hsml ⊢
     apply l₀.rqr hr hf h hb (l₀.floor hm (hl i hi) hf.ne_zero hh).1 hg hsml hp hd.nonneg
     intro k hk
     unfold ahw at hsml
     rw[baA.orders,l₀.center (hp k),div_le_one (Nat.cast_pos.mpr hs.pos)]
     exact Nat.cast_le.mpr (l₀.simple hthin hY (hl k hk) q (hp k) hf hb h
      ((div_lt_div_iff_of_pos_right Q.degree).mp hsml))
   intro k hk
   have hpk:=hp k
   cases hh':ax k with
   | true=>
    rw[hh'] at hpk
    left
    rw[baA.orders,l₀.center hpk,he]
    exact l₀.rpJ hm (hl k hk) q hpk hf hb
   | false=>
    rw[hh'] at hpk
    right
    refine⟨l₀.rqA q hpk,?_⟩
    simp[rqh,hs.ratio,hm.agl]
 push Not at ht
 left
 rw[he]
 refine⟨l₀.kut _,?_⟩
 intro i hi
 rw[baA.orders,l₀.center (hp i),Nat.eq_zero_of_not_pos
  (mt (bcj N (hp i).prime hf.ne_zero).mp (ht i hi)),Nat.cast_zero,zero_div]
theorem rqj{V':System}(hthin:l₀.ap0)(hY:l₀.coeff*3≤Q.Y)(q:bbV N G C)(hs:kCp G C E)(hm:l₀.Compatible Q E)
  (p:fyv l₀.u l₀.lim (fyZ Fν l₀.π V') (l₀.n+2) x d₀)
  (hbox:V'≤ba8 slots Ω 88021 28892 aEO)
  (hp:∀i,Parent (M i) (ax i))(hl:∀i∈U₀,l₀.h4A Q (M i))
  (hd:kCq N l₀.π (fun i=>l₀.image (M i)) U₀ Q l₀.n C l₀.D (d₀ 0) w
   (fun i=>rqh (ax i) G C))
  (hr:l₀.hHW Q U₀ M w)(hc:ido Q U₀ M count)(hf:Prime F)
  (hdiv:∀f∈enlarge (fyZ Fν l₀.π V'),l₀.π F∣f):
  Q.rpF (l₀.ahw Q) U₀ w count (baA.orders N l₀.π (fun i=>l₀.image (M i)) C F)
   (rate l₀.u l₀.D l₀.n (d₀ 0) (l₀.π F)):=by
 have he:rate l₀.u l₀.D l₀.n (d₀ 0) (l₀.π F)=l₀.h4x F:=by
  rw[p.volume];exact l₀.a5c hf.ne_zero
 by_cases ht:∃i∈U₀,F∈M i
 · obtain⟨i,hi,hh⟩:=ht
   have hu:l₀.π F∈l₀.image (M i):=by
    rw[←Ideal.mem_comap,l₀.center (hp i)]
    exact hh
   have hV':V'≠ ⊥ := by
    intro he
    have h:fyZ Fν l₀.π V'= ⊥ := by simp[fyZ,he]
    apply p.pos
    rw[h]
    exact bot_unique (fyN (by intro f hf _ _;rw[Submodule.mem_bot] at hf;simp[hf]))
   obtain⟨g,hg,hg',hg''⟩:=rp4 l₀.e hV' hf
    (l₀.prime (hp i)).ne_top hu hdiv
   have hb:baF F:=bb1 hg'' hg' (hbox hg)
   by_cases h:Fixed F
   · rw[he]
     exact l₀.rp2 q hs hm hp hd.nonneg hc hf h hb
   obtain⟨j,hj,hw⟩:=rqf q hb h
   have hy:=rp5 l₀.e hf (l₀.prime (hp i)).ne_top hu hj
   have hdim:Fintype.card (Fin 5)=l₀.n+2+Fintype.card ν:=by
    have:=l₀.add;rw[Fintype.card_fin];omega
   refine hd.rqg (E:=l₀.u) bb9 p.d3a p.second hdim ?_ hf.ne_zero hj hw hy
    (rp3 l₀.e l₀.u j F) ?_ ?_ ?_ ?_
   · intro i' _
     rw[l₀.center (hp i'),(hp i').size,l₀.add]
   · rw[he]
     exact(l₀.floor hm (hl i hi) hf.ne_zero hh).1
   · intro hsml k hk
     rw[he,ahw] at hsml
     rw[baA.orders,l₀.center (hp k),div_le_one (Nat.cast_pos.mpr hs.pos)]
     exact Nat.cast_le.mpr (l₀.simple hthin hY (hl k hk) q (hp k) hf hb h
      ((div_lt_div_iff_of_pos_right Q.degree).mp hsml))
   · intro hg hsml
     rw[he] at hg hsml ⊢
     apply l₀.rqr hr hf h hb (l₀.floor hm (hl i hi) hf.ne_zero hh).1 hg hsml hp hd.nonneg
     intro k hk
     unfold ahw at hsml
     rw[baA.orders,l₀.center (hp k),div_le_one (Nat.cast_pos.mpr hs.pos)]
     exact Nat.cast_le.mpr (l₀.simple hthin hY (hl k hk) q (hp k) hf hb h
      ((div_lt_div_iff_of_pos_right Q.degree).mp hsml))
   intro k hk
   have hpk:=hp k
   cases hh':ax k with
   | true=>
    rw[hh'] at hpk
    left
    rw[baA.orders,l₀.center hpk,he]
    exact l₀.rpJ hm (hl k hk) q hpk hf hb
   | false=>
    rw[hh'] at hpk
    right
    refine⟨l₀.rqA q hpk,?_⟩
    simp[rqh,hs.ratio,hm.agl]
 push Not at ht
 left
 rw[he]
 refine⟨l₀.kut _,?_⟩
 intro i hi
 rw[baA.orders,l₀.center (hp i),Nat.eq_zero_of_not_pos
  (mt (bcj N (hp i).prime hf.ne_zero).mp (ht i hi)),Nat.cast_zero,zero_div]
theorem rp9(hthin:l₀.ap0)(hY:l₀.coeff*3≤Q.Y)(q:bbV N G C)(hs:kCp G C E)(hm:l₀.Compatible Q E)
  (p:fyv l₀.u l₀.lim (fyZ Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀)
  (ht:j₀≤N.T)(hx:0<x)(hbox:N.V j₀≤ba8 slots Ω 88021 28892 aEO)
  (hn:Set.InjOn M U₀)(hp:∀i,Parent (M i) (ax i))
  (hw:∀i∈U₀,w i=l₀.aav E (ax i) (M i))
  (hl:∀i∈U₀,l₀.h4A Q (M i))(hr:l₀.hHW Q U₀ M w)(hc:ido Q U₀ M count)
  (hz:∀i∈U₀,age N C (M i)≤t i):
  Q.ree ℕ (l₀.ahw Q) (ratio d₀ 1) (ratio d₀ 2) U₀ w t count x (j₀/unitC C):=by
 have h:=l₀.targets q hs hm hn hp hw
 rw[←l₀.volume_eq p] at h
 exact rp8 p h.some hx ht le_rfl
  (by intro i hi;rw[l₀.center (hp i)];exact hz i hi)
  (fun _=>l₀.rqk hthin hY q hs hm p hbox hp hl h.some hr hc)
theorem pIC{V':System}{ρ₀:ℚ}{Z₀:R}(hthin:l₀.ap0)(hY:l₀.coeff*3≤Q.Y)(q:bbV N G C)(hs:kCp G C E)(hm:l₀.Compatible Q E)
  (p:fyv l₀.u l₀.lim (fyZ Fν l₀.π V') (l₀.n+2) x d₀)
  (ht:j₀≤N.T)(hx:0<x)(hbox:V'≤ba8 slots Ω 88021 28892 aEO)
  (hg₀:Z₀≠0)(hsub:V'≤aqm (N.V j₀) Z₀)
  (hout:∀i∈U₀,Z₀∉M i)
  (hρ:0≤ρ₀)
  (hfit:∀f∈enlarge (fyZ Fν l₀.π V'),
   (wt (fsQ l₀.u) f:ℚ)≤ρ₀*88024∧(wt (fsP l₀.u) f:ℚ)≤ρ₀*28896 ∧
   ∀i,(wt (fsT l₀.u i) f:ℚ)≤ρ₀*((l₀.lim i:ℚ)+1))
  (hn:Set.InjOn M U₀)(hp:∀i,Parent (M i) (ax i))
  (hw:∀i∈U₀,w i=l₀.aav E (ax i) (M i))
  (hl:∀i∈U₀,l₀.h4A Q (M i))(hr:l₀.hHW Q U₀ M w)(hc:ido Q U₀ M count)
  (hz:∀i∈U₀,age N C (M i)≤t i):
  Q.rpD ρ₀ ℕ (l₀.ahw Q) (ratio d₀ 1) (ratio d₀ 2) U₀ w t count x (j₀/unitC C):=by
 have h:=l₀.targets q hs hm hn hp hw
 have hvol:d₀ 0=l₀.W:=p.volume
 rw[←hvol] at h
 exact rqs p h.some hx ht le_rfl
  (by intro i hi;rw[l₀.center (hp i)];exact hz i hi)
  hg₀ hsub (by intro i hi;rw[l₀.center (hp i)];exact hout i hi) hρ hfit
  (fun _=>l₀.rqj hthin hY q hs hm p hbox hp hl h.some hr hc)
end Lens
end
section
set_option backward.isDefEq.respectTransparency false
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open ahk.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:aeP μ}
variable{k l:ℕ}
local notation "unitC" => baw.avW.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
variable{τ ι ν:Type} [Fintype τ][Fintype ι][Fintype ν]
variable{Q:aeH}
namespace Lens
variable(l₀:Lens τ ι ν)
local notation "Fν" => Param Ω ν
local instance:Infinite (Param Ω ν):=Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{j₀:ℕ}{d₀:ℕ→ℕ}
open a6D.Sections (rpQ dG9 prev_le dG8 rpK rqD rqC rqE)
local notation "CapA" => (![3119999,276799] : Fin 2 → ℕ)
local notation "CapD" => (92151602049024 * ∏ i, ((CapA i:ℚ)+1))
def Coherent(l:Lens τ ι ν):=
 ∃o:(ι ⊕ ν) ≃ Fin 2,Aligned slots l.u l.e o∧l.lim=adu o CapA
def reB(U₁:System):=6*(finrank Ω U₁:ℚ)/CapD
private theorem rp0
  {d:ℕ→ℕ}{U₁ U₂:System}(o:(ι ⊕ ν) ≃ Fin 2)
  (hlim:l₀.lim=adu o CapA)
  (p:fyv l₀.u l₀.lim (fyZ Fν l₀.π U₁) (l₀.n+2) x d)
  (hd:69200*(l₀.n+1).factorial*finrank Ω U₁ ≤
     69200*(l₀.n+1).factorial*finrank Ω U₂ +
     103*(∏i,(gone o CapA i+1))*d (l₀.n+1)):
  reB U₁≤reB U₂+((l₀.n+2:ℕ):ℚ)*(103/69200)*ratio d (l₀.n+1):=by
 have hs:6*d 0*(∏i,(gone o CapA i+1)) =
  ((l₀.n+1)+1)*(l₀.n+1).factorial*(92151602049024*(∏i,(CapA i+1))):=by
  rw[p.volume,hlim,rqp o CapA,
   show(l₀.n+2).factorial=(l₀.n+1+1)*(l₀.n+1).factorial from Nat.factorial_succ _]
  ring
 have zz:=dG9 (p.d3a.positive 0 (Nat.zero_le _)) hd hs
  (Finset.prod_pos fun _ _=>Nat.succ_pos _)
 change reB U₁≤reB U₂+((l₀.n+1+1:ℕ):ℚ)*(103/69200)*ratio d (l₀.n+1)
 rw[Nat.cast_add,Nat.cast_one]
 simpa only[reB,ratio,Nat.cast_prod,Nat.cast_add,Nat.cast_one] using zz
theorem mnc (hco : l₀.Coherent)
    (thin : l₀.ap0) (minY : l₀.coeff * 3 ≤ Q.Y) (q : bbV N G C)
    (hs : kCp G C E) (hm : l₀.Compatible Q E)
    (hbox : N.V j₀ ≤ ba8 slots Ω 88021 28892 CapA) (hjt : j₀ ≤ N.T)
    (hx : 0 < x) (hrank : x ≤ reB (N.V j₀))
    (hw : ∀ i ∈ U₀, 0 ≤ w i)
    (hprice : ∀ i ∈ U₀, Q.f*w i ≤ count i)
    (hn : ∀ i ∈ U₀, w i ≠ 0 → ∀ j ∈ U₀, w j ≠ 0 → M i = M j → i = j)
    (hp : ∀ i ∈ U₀, w i ≠ 0 → Parent (M i) (ax i) ∧ w i = l₀.aav E (ax i) (M i) ∧
      l₀.h4A Q (M i) ∧ age N C (M i) ≤ t i)
    (hc : ido Q U₀ M count) (hr : l₀.hHW Q U₀ M w)
    {W a₀ T : ℚ} {I : Finset κ} (rate : kC5 Q (l₀.ahw Q) W a₀ T)
    (hI : I ⊆ U₀) (hw₀ : W ≤ ∑ i ∈ I, w i) :
    rea (l₀.n+2) x (j₀ / unitC C) (mean I w t) a₀ T := by
  let J := I.filter (fun k => w k ≠ 0)
  have hj' : J ⊆ I := filter_subset _ _
  have hU := hj'.trans hI
  have hne (k : J) : w k ≠ 0 := (mem_filter.mp k.property).2
  have hp' (k : J) := hp k (hU k.property) (hne k)
  obtain ⟨o,hA,hlim⟩ := hco
  have hhlim : ∀ i, CapA i + 1 = 3120000 ∨ CapA i + 1 = 276800 := by
    intro i;fin_cases i <;> decide
  let r : τ → ℕ := fun x => Sum.elim (fun i : Fin 3 => ![88,43,0] i)
    (fun j => if CapA (o (.inl j))+1 = 3120000 then 4643 else 412) (l₀.u.symm x)
  have rx (i : Fin 3) : r (rqG l₀.u i) = ![88,43,0] i := by simp [r,rqG]
  have rs (i : ι) : r (rqv l₀.u i) =
      if CapA (o (.inl i))+1 = 3120000 then 4643 else 412 := by simp [r,rqv]
  obtain ⟨s,j,c,pair,mults,hg,hout,weights⟩ := rpQ l₀.e r (J.image M)
    (by intro p h;obtain ⟨k,hk,rfl⟩ := mem_image.mp h;exact (hp' ⟨k,hk⟩).1.prime)
  let g : R := ∏ i ∈ s, a6D.Sections.factor (l₀.e (.inl (j i))) (c i)
  have gj : wt (fsQ slots) g = 131 := by
    unfold g
    rw [weights _ (bcs slots), rqD hA r, rx, rx, rx];rfl
  have gi : wt (fsP slots) g = 43 := by
    unfold g
    rw [weights _ (bcr slots), rqC hA r, rx, rx];rfl
  have gs (i : ι) : wt (fsT slots (o (.inl i))) g =
      if CapA (o (.inl i))+1 = 3120000 then 4643 else 412 := by
    unfold g
    rw [weights _ (fy8 slots _), rqE hA r i]
    exact rs i
  let V := fun k : ℕ => aqm (N.V j₀) (g^k)
  let L := fun k : ℕ => if k = 0 then x else reB (V k)
  refine ⟨L,if_pos rfl,?_,?_⟩
  · have hzero : V 672 = ⊥ := (hA.rpN hhlim hg gj gi gs hbox (le_refl 672)).2.1 rfl
    change reB (V 672) = 0
    rw [hzero,reB,finrank_bot,Nat.cast_zero,mul_zero,zero_div]
  intro k hk
  by_cases h : L k ≤ L (k+1)
  · exact Or.inl h
  right
  have hL : L k ≤ reB (V k) := by
    by_cases he : k = 0
    · subst k
      have hz : V 0 = N.V j₀ := by
        ext f
        change g^0*f ∈ N.V j₀ ↔ f ∈ N.V j₀
        simp
      simpa only [L,if_pos rfl,hz] using hrank
    simp [L,he]
  have hN : L (k+1) = reB (V (k+1)) := by simp [L]
  have hM : 0 < reB (V k) := by
    apply lt_of_le_of_lt _ ((lt_of_not_ge h).trans_le hL)
    rw [hN]
    unfold reB
    exact div_nonneg (by positivity) (by positivity)
  obtain ⟨hv,_,hfit⟩ := hA.rpN hhlim hg gj gi gs hbox hk.le
  letI := (fyC slots Ω 88021 28892 CapA).2
  letI : Module.Finite Ω (V k) := Submodule.finiteDimensional_of_le hv
  let _ : LinearOrder τ := LinearOrder.lift' (Fintype.equivFin τ) (Fintype.equivFin τ).injective
  obtain ⟨d,hd⟩ := hA.data MonomialOrder.lex l₀.card hv hM le_rfl
  have discountAB (a b : ℕ) (h₁ : a*(88+43+0) ≤ b*88024)
      (h₂ : a*(43+2*0) ≤ b*28896)
      (h₃ : ∀ i, a*(if CapA (o (.inl i))+1 = 3120000 then 4643 else 412) ≤ b*(CapA (o (.inl i))+1)) :
      a*(l₀.n+1).factorial * finrank Ω (V k) ≤
        a*(l₀.n+1).factorial * finrank Ω (aqm (V k) g) +
        b*(∏ i, (gone o CapA i + 1)) * d (l₀.n+1) := by
    have hab := a6D.Sections.balanced l₀.u (adu o CapA) s j
      (fun i => algebraMap Ω Fν (c i)) (a:=a) (b:=b)
      (by rw [mults,mults,mults,rx,rx,rx];exact h₁)
      (by rw [mults,mults,rx,rx];exact h₂)
      (by intro i;rw [mults,rs];exact h₃ i)
    exact hA.rpW (n:=l₀.n+1) (a:=a) (b:=b)
      (V:=V k) (H:=fy4 l₀.u Fν (adu o CapA)) (d:=d)
      MonomialOrder.lex hv s j c l₀.card hd.d3a pair hab
  have dh := discountAB 69200 103 (by decide) (by decide)
    (by intro i;rcases hhlim (o (.inl i)) with hi|hi <;> rw [hi] <;> decide)
  have hnext : aqm (V k) g = V (k+1) := by
    ext f
    change g^k*(g*f) ∈ N.V j₀ ↔ g^(k+1)*f ∈ N.V j₀
    rw [pow_succ,mul_assoc]
  change 69200 * (l₀.n+1).factorial * finrank Ω (V k) ≤
    69200 * (l₀.n+1).factorial * finrank Ω (aqm (V k) g) +
    103 * (∏ i, (gone o CapA i + 1)) * d (l₀.n+1) at dh
  rw [hnext] at dh
  have p : fyv l₀.u l₀.lim (fyZ Fν l₀.π (V k))
      (l₀.n+2) (reB (V k)) d := by rw [hlim]; exact hd
  have step := l₀.rp0 o hlim p dh
  have inside : V k ≤ ba8 slots Ω 88021 28892 aEO := by
    intro f hf
    obtain ⟨ha,hb,he⟩ := (ba9 slots).mp (hv hf)
    refine (ba9 slots).mpr ⟨ha,hb,fun n => (he n).trans ?_⟩
    fin_cases n <;> decide
  have hpw (i : J) : g^k ∉ M i := fun z =>
    hout (M i) (mem_image_of_mem M i.property) ((hp' i).1.prime.mem_of_pow_mem k z)
  have aDU : Q.rpD (1-(k:ℚ)/672) ℕ (l₀.ahw Q) (ratio d 1) (ratio d 2)
      I w t count (reB (V k)) (j₀ / unitC C) := by
    apply aeH.rpD.inclusion hj' (fun i hi hn => by
      by_contra hh;exact hn (mem_filter.mpr ⟨hi,hh⟩))
    exact l₀.pIC (M:=fun i : J => M i) (ax:=fun i => ax i)
      thin minY q hs hm p hjt hM inside (pow_ne_zero k hg) le_rfl
      (fun i _ => hpw i)
      (by have hkk : (k:ℚ) < 672 := by exact_mod_cast hk
          linarith only [hkk])
      (by rw [hlim];exact hfit)
      (fun i _ m _ he => Subtype.ext (hn i (hU i.property) (hne i)
        m (hU m.property) (hne m) he))
      (fun i => (hp' i).1) (fun i _ => (hp' i).2.1) (fun i _ => (hp' i).2.2.1)
      (l₀.rqq hr hU) (hc.lift hU) (fun i _ => (hp' i).2.2.2)
  have hz := aDU.agu rate (fun i hi => hw i (hI hi)) hw₀ (fun i hi => hprice i (hI hi))
  have hkx := aDU.1.pos
  have hd' := Q.good
  rw [hm.size] at hd'
  unfold rpB at hd'
  have hpr := prev_le (n:=l₀.n+2) (q:=ratio d) hd' hkx (p.kCz 1 (by omega))
  refine ⟨ratio d 1, ratio d 2 / ratio d 1, hkx, aDU.2.1,
    div_nonneg aDU.1.nonneg hkx.le, ?_, dG8 hkx hz⟩
  rw [hN]
  exact hL.trans (step.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpr (by positivity))))
def Witness(l:Lens τ ι ν)(N:Net Ω (Fin 5))(C j:ℕ)(u a₀ T:ℚ):=
 ∃targets:Finset (Ideal R),(∀p∈targets,p.IsPrime) ∧
 ∀{V:System} {d:ℕ→ℕ} {x ρ:ℚ} {g:R},
  0<x→0≤ρ→ g≠0 →
  V≤aqm (N.V j) g→V≤ba8 slots Ω 88021 28892 CapA →
  (∀i∈targets,g∉i) →
  fyv l.u l.lim (fyZ Fν l.π V) (l.n+2) x d →
  (∀f∈enlarge (fyZ Fν l.π V),
   (wt (fsQ l.u) f:ℚ)≤ρ*88024∧(wt (fsP l.u) f:ℚ)≤ρ*28896 ∧
   ∀i,(wt (fsT l.u i) f:ℚ)≤ρ*((l.lim i:ℚ)+1)) →
  ratio d 1≤ρ ∧
   (max 0 (j/unitC C-u-a₀*(ρ-ratio d 1)))^2≤T^2*((ratio d 1)^2-ratio d 2)
theorem rqF
  (thin:l₀.ap0)(minY:l₀.coeff*3≤Q.Y)(q:bbV N G C)
  (hs:kCp G C E)(hm:l₀.Compatible Q E)
  (hjt:j₀≤N.T)
  (hw:∀i∈U₀,0≤w i)
  (hprice:∀i∈U₀,Q.f*w i≤count i)
  (hn:∀i∈U₀,w i≠0→ ∀j∈U₀,w j≠0→M i=M j→i=j)
  (hp:∀i∈U₀,w i≠0→ Parent (M i) (ax i)∧w i=l₀.aav E (ax i) (M i) ∧
   l₀.h4A Q (M i)∧age N C (M i)≤t i)
  (hc:ido Q U₀ M count)(hr:l₀.hHW Q U₀ M w)
  {W a₀ T:ℚ}{I:Finset κ}(rate:kC5 Q (l₀.ahw Q) W a₀ T)
  (hI:I⊆U₀)(hw₀:W≤ ∑i∈I,w i):
  l₀.Witness N C j₀ (mean I w t) a₀ T:=by
 let J:=I.filter (fun k=>w k≠0)
 have hj':J⊆I:=filter_subset _ _
 have hU:=hj'.trans hI
 have hne (k:J):w k≠0:=(mem_filter.mp k.property).2
 have hp' (k:J):=hp k (hU k.property) (hne k)
 refine⟨J.image M,?_,?_⟩
 · intro p h
   obtain⟨k,hk,rfl⟩:=mem_image.mp h
   exact(hp' ⟨k,hk⟩).1.prime
 intro V d x ρ g hM hρ hg hsub hv hout p hfit
 have inside:V≤ba8 slots Ω 88021 28892 aEO:=by
  intro f hf
  obtain⟨ha,hb,he⟩:=(ba9 slots).mp (hv hf)
  refine(ba9 slots).mpr ⟨ha,hb,fun n=>(he n).trans ?_⟩
  fin_cases n<;>decide
 have aDU:Q.rpD ρ ℕ (l₀.ahw Q) (ratio d 1) (ratio d 2)
   I w t count x (j₀/unitC C):=by
  apply aeH.rpD.inclusion hj' (fun i hi hn=>by
   by_contra hh;exact hn (mem_filter.mpr ⟨hi,hh⟩))
  exact l₀.pIC (M:=fun i:J=>M i) (ax:=fun i=>ax i)
   thin minY q hs hm p hjt hM inside hg hsub
   (fun i _=>hout (M i) (mem_image_of_mem M i.property)) hρ hfit
   (fun i _ m _ he=>Subtype.ext (hn i (hU i.property) (hne i)
    m (hU m.property) (hne m) he))
   (fun i=>(hp' i).1) (fun i _=>(hp' i).2.1) (fun i _=>(hp' i).2.2.1)
   (l₀.rqq hr hU) (hc.lift hU) (fun i _=>(hp' i).2.2.2)
 exact⟨aDU.2.1,aDU.agu rate
  (fun i hi=>hw i (hI hi)) hw₀ (fun i hi=>hprice i (hI hi))⟩
structure n4R(l₀:Lens τ ι ν) (N:Net Ω (Fin 5)) (C:ℕ) (Q:aeH)
  {μ:ℚ}(rows:aeP μ){κ:Type}(U₀:Finset κ)(w t count:κ→ℚ):Prop where
 nonneg:∀i∈U₀,0≤w i
 time:∀i∈U₀,0≤t i
 agx:∀i∈U₀,Q.f*w i≤count i
 axa:∀I⊆U₀,0<(∑i∈I,w i)→ ∀i<rows.n,0<rows.R i →
  ∀(j:ℕ) (d:ℕ→ℕ),j≤N.T→(j:ℚ)/unitC C=rows.level i →
   fyv l₀.u l₀.lim (fyZ Fν l₀.π (N.V j)) (l₀.n+2) (rows.R i) d →
    Q.ree ℕ (l₀.ahw Q) (ratio d 1) (ratio d 2) I w t count (rows.R i) (rows.level i)
 reT:l₀.Coherent →
  (∀j,N.V j≤ba8 slots Ω 88021 28892 CapA) →
  (∀i<rows.n,0<rows.R i→ ∃j:ℕ,j≤N.T∧(j:ℚ)/unitC C=rows.level i ∧
   rows.R i≤reB (N.V j)) →
  ∀{W a T:ℚ} {I:Finset κ},kC5 Q (l₀.ahw Q) W a T →
   I⊆U₀→ W≤ ∑i∈I,w i→ ∀i<rows.n,0<rows.R i →
   rea (l₀.n+2) (rows.R i) (rows.level i) (mean I w t) a T
 witness:∀{W a T:ℚ} {I:Finset κ},kC5 Q (l₀.ahw Q) W a T →
  I⊆U₀→ W≤ ∑i∈I,w i→ ∀j,j≤N.T →
  l₀.Witness N C j (mean I w t) a T
theorem nVg(thin:l₀.ap0)(minY:l₀.coeff*3≤Q.Y)(q:bbV N G C)(hs:kCp G C E)(hm:l₀.Compatible Q E)
  (hbox:∀j,N.V j≤ba8 slots Ω 88021 28892 aEO)
  (hw:∀i∈U₀,0≤w i)(ht:∀i∈U₀,0≤t i)
  (hprice:∀i∈U₀,Q.f*w i≤count i)
  (hn:∀i∈U₀,w i≠0→ ∀j∈U₀,w j≠0→M i=M j→i=j)
  (hp:∀i∈U₀,w i≠0→ Parent (M i) (ax i)∧w i=l₀.aav E (ax i) (M i) ∧
   l₀.h4A Q (M i)∧age N C (M i)≤t i)
  (hc:ido Q U₀ M count)(hr:l₀.hHW Q U₀ M w):l₀.n4R N C Q rows U₀ w t count:=by
 refine⟨hw,ht,hprice,?_,?_,?_⟩
 intro I hI _ i hi hR
 intro j d hj he hd
 let J:=I.filter (fun k=>w k≠0)
 have hj':J⊆I:=filter_subset _ _
 have hU:=hj'.trans hI
 have hne (k:J):w k≠0:=(mem_filter.mp k.property).2
 have hp' (k:J):=hp k (hU k.property) (hne k)
 rw[←he]
 apply aeH.ree.inclusion hj' (fun k hk hn=>by
  by_contra h;exact hn (mem_filter.mpr ⟨hk,h⟩))
 exact l₀.rp9 (M:=fun k:J=>M k) (ax:=fun k=>ax k) thin minY q hs hm hd hj hR (hbox j)
  (fun k _ i _ h=>Subtype.ext (hn k (hU k.property) (hne k) i (hU i.property) (hne i) h))
  (fun k=>(hp' k).1) (fun k _=>(hp' k).2.1) (fun k _=>(hp' k).2.2.1)
  (l₀.rqq hr hU) (hc.lift hU) (fun k _=>(hp' k).2.2.2)
 intro hco hb hl W a T I rate hI hw₀ i hi hR
 obtain⟨j,hj,he,hj'⟩:=hl i hi hR
 rw[←he]
 exact l₀.mnc hco thin minY q hs hm (hb j) hj hR hj'
  hw hprice hn hp hc hr rate hI hw₀
 intro W a T I rate hI hw₀ j hj
 exact l₀.rqF thin minY q hs hm hj hw hprice hn hp hc hr rate hI hw₀
end Lens
end
end ahk.Geo
end
namespace ahk.Certificate
structure nfu where
 d:ℕ
 y:ℕ
 second:ℕ
 aL6:ℕ
 u:ℕ
 v:ℕ
 m:ℕ
 b:ℕ
 cross:ℕ
 base:ℕ
 static:ℕ
 aaK:ℕ
structure nfu.Valid(C:nfu) (P:aeH) (S:ℕ) (cut:ℚ):Prop where
 den:0<C.d
 volume:P.E*P.V≤rat C.d C.second
 degree:rat C.d C.y≤P.Y
 aAY:P.E^2*P.V≤rat C.d C.aL6*(P.E-1)
 agl:3≤P.E
 positive:0<cut
 kXI:P.E≤rat S C.u*P.Y*(P.E+1)
 slope:2*P.E*P.V*P.Y^2≤rat (S*S) C.v*P.Y*(P.E+1)
 intercept':1≤rat S C.m*P.Y*cut
 slope':P.V*P.Y^2*cut^2≤rat (S*S) C.b*P.Y*cut
 transition:P.E≤rat C.d C.cross*(P.E-1)
 limit:P.C≤rat C.d C.base*P.L
 length:0≤P.L
 cubic:P.A*P.C^3≤P.f*rat C.d C.static
 save:rat 1000 C.aaK≤P.aaK
 af6:2*P.E*P.V*P.Y≤2*rat C.d C.second*rat C.d (C.y+1)
 aOD:1001≤C.aaK→ P.E≤103/100*rat S C.m*(cut*P.Y*(100/109))*(P.E+1)
 tilt':1001≤C.aaK→2*P.E*P.V*(cut*P.Y*(100/109))^2 ≤
  174/100*rat (S*S) C.b*(cut*P.Y*(100/109))*(P.E+1)
-- [ag1 esp_quinticrows_nat: dualRate]
private theorem rpX(a b:ℕ):Nat.add a b=a+b:=rfl
private theorem rpY(a b:ℕ):Nat.mul a b=a*b:=rfl
def nfu.check(C:nfu)(S W a T:ℕ):Bool:=
 let s2:=Nat.mul S S
 let s3:=Nat.mul s2 S
 let a2:=Nat.mul a a
 let wcd:=Nat.mul W C.d
 let aw:=Nat.mul a W
 let ay:=Nat.mul a C.y
 Nat.ble 1 W && Nat.ble 1 a && Nat.ble 1 T &&
 Nat.ble (Nat.mul C.second s3) (Nat.mul (Nat.mul T T) wcd) &&
 ((Nat.ble (Nat.mul S C.d) ay &&
  Nat.ble (Nat.mul C.aL6 s3) (Nat.mul wcd a2) &&
  ((Nat.ble (Nat.add (Nat.mul C.u W) C.v) aw &&
   Nat.ble (Nat.add (Nat.mul C.m W) C.b) aw) ||
   Nat.ble (Nat.mul C.cross S) ay)) ||
  (Nat.ble (9*S*C.d) (10*a*C.y) &&
  Nat.ble (1000*S*C.d) (a*C.y*C.aaK) &&
  Nat.ble (Nat.add (Nat.mul C.m W) C.b) aw &&
  Nat.ble (2*C.second*S^3*C.y+W*a*S*C.d^2) (2*W*a^2*C.y*C.d) &&
  Nat.ble (2*C.second*(C.y+1)*S^2) (W*a*C.d^2)) ||
  (Nat.ble 1001 C.aaK &&
  Nat.ble (1000*S*C.d) (a*C.y*C.aaK) &&
  Nat.ble (2*C.second*(C.y+1)*S^2) (W*a*C.d^2) &&
  Nat.ble (109*C.m) (100*a) &&
  Nat.ble (103*C.m*W+174*C.b) (100*a*W) &&
  Nat.ble (Nat.add (Nat.mul C.m W) C.b) aw &&
  Nat.ble (C.aL6*S^3) (W*a^2*C.d))) &&
 Nat.ble (Nat.mul C.base S) (Nat.mul a C.d) &&
 Nat.ble (Nat.mul C.static (Nat.mul s3 S)) (Nat.mul (Nat.mul a2 a) wcd)
variable{C:nfu}{S W a T:ℕ}{P:aeH}{cut:ℚ}
theorem oto{u v:ℕ}(hS:0<S)(h:u*W+v≤a*W):
  rat S u*rat S W+rat (S*S) v≤rat S a*rat S W:=by
 have hs:(0:ℚ)<S:=by exact_mod_cast hS
 have hv:=Nat.cast_le (α:=ℚ) |>.mpr h
 unfold rat
 push_cast at hv ⊢
 field_simp
 linarith only[hv]
private theorem nfu.rpO(hS:0<S)(HC:C.Valid P S cut)
  (hW:0<W)(ha:0<a)
  (h:9*S*C.d≤10*a*C.y∧1000*S*C.d≤a*C.y*C.aaK ∧
   C.m*W+C.b≤a*W ∧
   2*C.second*S^3*C.y+W*a*S*C.d^2≤2*W*a^2*C.y*C.d ∧
   2*C.second*(C.y+1)*S^2≤W*a*C.d^2):
  Gap.rpz P.E (rat S W/(P.V*P.Y^2)) (rat S a*P.Y) cut P.aaK:=by
 obtain⟨ho,hs,hm,hx,hb⟩:=h
 have hS':0<(S:ℚ):=by exact_mod_cast hS
 have hd:0<(C.d:ℚ):=by exact_mod_cast HC.den
 have hy:=P.degree
 have hv:=P.volume
 have hA:=hKp hS ha
 have hW':=hKp hS hW
 have hy₀:=mul_le_mul_of_nonneg_left HC.degree hA.le
 have one:(9:ℚ)/10≤rat S a*rat C.d C.y:=by
  unfold rat
  field_simp
  have hh:=Nat.cast_le (α:=ℚ) |>.mpr ho
  push_cast at hh
  linarith only[hh]
 refine⟨one.trans hy₀, ?_, ?_, ?_, ?_⟩
 · calc
    1≤rat S a*rat C.d C.y*rat 1000 C.aaK:=by
     unfold rat
     field_simp
     have hh:=Nat.cast_le (α:=ℚ) |>.mpr hs
     push_cast at hh ⊢
     linarith only[hh]
    _≤_:=mul_le_mul hy₀ HC.save (by unfold rat;positivity) (mul_nonneg hA.le hy.le)
 · have hc:=HC.positive
   have hu:=oto hS hm
   have h₀:=mul_le_mul_of_nonneg_right HC.intercept' hW'.le
   have h₁:=mul_le_mul_of_nonneg_right hu (show 0≤P.Y*cut by positivity)
   field_simp
   linarith only[h₀,h₁,HC.slope']
 · have hx':2*rat C.d C.second*rat C.d C.y+rat S W*rat S a ≤
     2*rat S W*rat S a^2*rat C.d C.y:=by
    unfold rat
    field_simp
    have hh:=Nat.cast_le (α:=ℚ) |>.mpr hx
    push_cast at hh
    linarith only[hh]
   have hCy:0<rat C.d C.y:=by
    by_contra! hn
    linarith only[one,mul_nonpos_of_nonneg_of_nonpos hA.le hn]
   have h₁:2*P.E*P.V*rat C.d C.y+rat S W*rat S a ≤
     2*rat S W*rat S a^2*rat C.d C.y:=by
    linarith only[hx',mul_le_mul_of_nonneg_right HC.volume hCy.le]
   have hbase:2*P.E*P.V≤2*rat S W*rat S a^2:=by
    apply le_of_mul_le_mul_right _ hCy
    linarith only[h₁,mul_nonneg hW'.le hA.le]
   have step:=mul_nonneg (sub_nonneg.mpr hbase) (sub_nonneg.mpr HC.degree)
   have hY:2*P.E*P.V*P.Y+rat S W*rat S a≤2*rat S W*rat S a^2*P.Y:=by
    linarith only[step,h₁]
   rw[div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (show 0<P.V*P.Y^2 by positivity)]
   linarith only[mul_le_mul_of_nonneg_right hY hy.le]
 · have hb':2*rat C.d C.second*rat C.d (C.y+1)≤rat S W*rat S a:=by
    unfold rat
    field_simp
    have hh:=Nat.cast_le (α:=ℚ) |>.mpr hb
    push_cast at hh ⊢
    linarith only[hh]
   have hY:2*P.E*P.V*P.Y≤rat S W*rat S a:=by
    exact le_trans (by linarith only[HC.af6]) hb'
   rw[div_mul_eq_mul_div,le_div_iff₀ (show 0<P.V*P.Y^2 by positivity)]
   linarith only[mul_le_mul_of_nonneg_right hY hy.le]
private theorem nfu.rpP(hS:0<S)(HC:C.Valid P S cut)
  (hW:0<W)(ha:0<a)
  (h:1001≤C.aaK∧1000*S*C.d≤a*C.y*C.aaK ∧
   2*C.second*(C.y+1)*S^2≤W*a*C.d^2∧109*C.m≤100*a ∧
   103*C.m*W+174*C.b≤100*a*W∧C.m*W+C.b≤a*W ∧
   C.aL6*S^3≤W*a^2*C.d):
  Gap.Tilt P.E (rat S W) P.V (rat S a) P.Y cut P.aaK:=by
 obtain⟨hen,hs,hb,ho,hl,hm,hq⟩:=h
 have hS':0<(S:ℚ):=by exact_mod_cast hS
 have hd:0<(C.d:ℚ):=by exact_mod_cast HC.den
 have hy:=P.degree
 have hv:=P.volume
 have hE:=lt_trans zero_lt_one P.agl
 have hA:=hKp hS ha
 have hW':=hKp hS hW
 have hy₀:=mul_le_mul_of_nonneg_left HC.degree hA.le
 have hc:=HC.positive
 let U:=Gap.top P.Y cut
 have hU:0<U:=by unfold U Gap.top;positivity
 refine⟨?_,?_,?_,?_,Or.inl ⟨?_,?_⟩⟩
 · calc
    1≤rat S a*rat C.d C.y*rat 1000 C.aaK:=by
     unfold rat
     field_simp
     have hh:=Nat.cast_le (α:=ℚ) |>.mpr hs
     push_cast at hh ⊢
     linarith only[hh]
    _≤_:=mul_le_mul hy₀ HC.save (by unfold rat;positivity) (mul_nonneg hA.le hy.le)
 · apply HC.af6.trans
   unfold rat
   field_simp
   have hh:=Nat.cast_le (α:=ℚ) |>.mpr hb
   push_cast at hh ⊢
   linarith only[hh]
 · have hu:109*rat S C.m≤100*rat S a:=by
    unfold rat
    field_simp
    have hh:=Nat.cast_le (α:=ℚ) |>.mpr ho
    push_cast at hh
    linarith only[hh]
   unfold Gap.top
   linarith only[HC.intercept',mul_le_mul_of_nonneg_right hu (show 0≤P.Y*cut by positivity)]
 · have h₁:rat C.d C.aL6≤rat S W*rat S a^2:=by
    unfold rat
    field_simp
    have hh:=Nat.cast_le (α:=ℚ) |>.mpr hq
    push_cast at hh
    linarith only[hh]
   have hh:=HC.aAY.trans (mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr P.agl.le))
   calc
    P.E^2≤rat S W*rat S a^2*(P.E-1)/P.V:=(le_div_iff₀ hv).mpr hh
    _=rat S W/(P.V*U^2)*(rat S a*U)^2*(P.E-1):=by field_simp
 · have hu:103*rat S C.m*rat S W+174*rat (S*S) C.b ≤
     100*rat S a*rat S W:=by
    unfold rat
    push_cast
    field_simp
    have hh:=Nat.cast_le (α:=ℚ) |>.mpr hl
    push_cast at hh
    linarith only[hh]
   have h₁:P.E≤103/100*rat S C.m*U*(P.E+1):=HC.aOD hen
   have h₂:2*P.E*P.V*U^2≤174/100*rat (S*S) C.b*U*(P.E+1):=HC.tilt' hen
   have h₀:=mul_le_mul_of_nonneg_right h₁ hW'.le
   have h₃:=mul_le_mul_of_nonneg_right hu (show 0≤U*(P.E+1) by positivity)
   change P.E*(rat S W/(P.V*U^2)+2) ≤
    rat S W/(P.V*U^2)*(rat S a*U)*(P.E+1)
   field_simp
   linarith only[h₀,h₂,h₃]
 · have hu:=oto hS hm
   have h₀:=mul_le_mul_of_nonneg_right HC.intercept' hW'.le
   have h₁:=mul_le_mul_of_nonneg_right hu (show 0≤P.Y*cut by positivity)
   unfold Gap.top
   field_simp
   linarith only[h₀,h₁,HC.slope']
theorem nfu.check.sound(hS:0<S)(HC:C.Valid P S cut)
  (h:C.check S W a T=true):kC5 P cut (rat S W) (rat S a) (rat S T):=by
 have hS':0<(S:ℚ):=by exact_mod_cast hS
 have hd:0<(C.d:ℚ):=by exact_mod_cast HC.den
 have he:=sub_pos.mpr P.agl
 have hy:=P.degree
 have hv:=P.volume
 unfold nfu.check at h
 dsimp only at h
 simp only[Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,rpX,rpY,and_assoc] at h
 obtain⟨hW1,ha1,hT1,hq0,hcase,hb,hc0⟩:=h
 have hW:0<W:=by omega
 have ha:0<a:=by omega
 have hT:0<T:=by omega
 have hq:C.second*S^3≤T^2*W*C.d:=by
  rw[show C.second*S^3=C.second*(S*S*S) by ring,
    show T^2*W*C.d=T*T*(W*C.d) by ring];exact hq0
 have hc:C.static*S^4≤a^3*W*C.d:=by
  rw[show C.static*S^4=C.static*(S*S*S*S) by ring,
    show a^3*W*C.d=a*a*a*(W*C.d) by ring];exact hc0
 have hA:=hKp hS ha
 have hW':=hKp hS hW
 have hy₀:=mul_le_mul_of_nonneg_left HC.degree hA.le
 refine⟨HC.agl,hW',hA,hKp hS hT,HC.volume.trans ?_, ?_,⟨?_,?_⟩⟩
 · unfold rat
   field_simp
   have hh:=Nat.cast_le (α:=ℚ) |>.mpr hq
   push_cast at hh
   linarith only[hh]
 · rcases hcase with (⟨hy',hq'0,hl⟩|av2)|aOD
   · left
     have hq':C.aL6*S^3≤W*a^2*C.d:=by
      rw[show C.aL6*S^3=C.aL6*(S*S*S) by ring,
        show W*a^2*C.d=W*C.d*(a*a) by ring];exact hq'0
     refine⟨?_,?_,?_⟩
     · apply le_trans _ hy₀
       unfold rat
       field_simp
       have hh:=Nat.cast_le (α:=ℚ) |>.mpr hy'
       push_cast at hh
       linarith only[hh]
     · have h₁:rat C.d C.aL6≤rat S W*rat S a^2:=by
        unfold rat
        field_simp
        have hh:=Nat.cast_le (α:=ℚ) |>.mpr hq'
        push_cast at hh
        linarith only[hh]
       have hh:=HC.aAY.trans (mul_le_mul_of_nonneg_right h₁ he.le)
       calc
        P.E^2≤rat S W*rat S a^2*(P.E-1)/P.V:=(le_div_iff₀ hv).mpr hh
        _=_:=by field_simp
     · rcases hl with hl|hl
       · left
         have hE:0<P.E:=lt_trans zero_lt_one P.agl
         have hc:=HC.positive
         constructor
         · have hu:=oto hS hl.1
           have h₀:=mul_le_mul_of_nonneg_right HC.kXI hW'.le
           have h₁:=mul_le_mul_of_nonneg_right hu (show 0≤P.Y*(P.E+1) by positivity)
           field_simp
           linarith only[h₀,h₁,HC.slope]
         have hu:=oto hS hl.2
         have h₀:=mul_le_mul_of_nonneg_right HC.intercept' hW'.le
         have h₁:=mul_le_mul_of_nonneg_right hu (show 0≤P.Y*cut by positivity)
         field_simp
         linarith only[h₀,h₁,HC.slope']
       · right
         have h₁:rat C.d C.cross≤rat S a*rat C.d C.y:=by
          unfold rat
          field_simp
          have hh:=Nat.cast_le (α:=ℚ) |>.mpr hl
          push_cast at hh
          linarith only[hh]
         exact HC.transition.trans (mul_le_mul_of_nonneg_right (h₁.trans hy₀) he.le)
   · exact Or.inr (Or.inl (nfu.rpO hS HC hW ha av2))
   · exact Or.inr (Or.inr (nfu.rpP hS HC hW ha aOD))
 · have h₁:rat C.d C.base≤rat S a:=by
    exact(div_le_div_iff₀ hd hS').mpr (by exact_mod_cast hb)
   exact HC.limit.trans (mul_le_mul_of_nonneg_right h₁ HC.length)
 · apply HC.cubic.trans
   rw[mul_assoc]
   apply mul_le_mul_of_nonneg_left _ P.rate.le
   unfold rat
   field_simp
   have hh:=Nat.cast_le (α:=ℚ) |>.mpr hc
   push_cast at hh
   linarith only[hh]
end ahk.Certificate
namespace ahk.Certificate.Interval
def mg0:aeH:=
 ⟨3,(15959/1000),(179983597752/1332089297027),(95307986/24914673),(359044779565521/166511162128375),11,(1270500968659183/1000000000000000000),(3/100),Or.inl rfl,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dg0:nfu:=⟨1000000000000000000000,3825375753476676173915,2156280545857391139494,2300426581411732414946,24599787,9727676534956444,22587668,5981749139843208,1069589422407794015310,196025504168853739954,424589783367142790636,1000⟩
theorem reG:dg0.Valid mg0 100000000 (1002473/866200):=by
 constructor<;>norm_num[dg0,mg0,rat]
def mh0:aeH:=
 ⟨4,(15959/1000),(179983597752/1332089297027),(3389035031273/1149396914400),(478726372754028/166511162128375),11,(1270500968659183/1000000000000000000),(303/10000),Or.inr rfl,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dh0:nfu:=⟨1000000000000000000000,2948533260194212332748,2156280545857391139494,2300426581411732414946,31915335,7497924297152249,30116891,4486311854882406,1069589422407794015310,261367338891804986606,996470338668761958221,1000⟩
theorem reL:dh0.Valid mh0 100000000 (346855658/308010091):=by
 constructor<;>norm_num[dh0,mh0,rat]
def mg1:aeH:=
 ⟨3,(8187/500),(179983597752/1332089297027),(95307986/24914673),(368381428698906/166511162128375),11,(1270500968659183/1000000000000000000),(3/100),Or.inl rfl,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dg1:nfu:=⟨1000000000000000000000,3825375753476676173915,2212352757558050160917,2356254979332347686669,24636606,9742236211465211,22587668,5981749139843208,1065044880967867828802,201122977959822741902,458581862446623207292,1000⟩
theorem reH:dg1.Valid mg1 100000000 (1002473/866200):=by
 constructor<;>norm_num[dg1,mg1,rat]
def mh1:aeH:=
 ⟨4,(8187/500),(179983597752/1332089297027),(3389035031273/1149396914400),(491175238265208/166511162128375),11,(1270500968659183/1000000000000000000),(303/10000),Or.inr rfl,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dh1:nfu:=⟨1000000000000000000000,2948533260194212332748,2212352757558050160917,2356254979332347686669,31963104,7509146643193616,30116891,4486311854882406,1065044880967867828802,268163970613096989202,1076246395180927219166,1000⟩
theorem reM:dh1.Valid mh1 100000000 (346855658/308010091):=by
 constructor<;>norm_num[dh1,mh1,rat]
def mg2:aeH:=
 ⟨3,(4371/250),(179983597752/1332089297027),(95307986/24914673),(393354152886996/166511162128375),11,(1270500968659183/1000000000000000000),(3/100),Or.inl rfl,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dg2:nfu:=⟨1000000000000000000000,3825375753476676173915,2362329034636921278458,2505639458965780856137,24726961,9777966036392601,22587668,5981749139843208,1060664887163309876244,214757184966992843497,558309360331308065293,1000⟩
theorem reI:dg2.Valid mg2 100000000 (1002473/866200):=by
 constructor<;>norm_num[dg2,mg2,rat]
def mh2:aeH:=
 ⟨4,(4371/250),(179983597752/1332089297027),(3389035031273/1149396914400),(524472203849328/166511162128375),11,(1270500968659183/1000000000000000000),(303/10000),Or.inr rfl,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dh2:nfu:=⟨1000000000000000000000,2948533260194212332748,2362329034636921278458,2505639458965780856137,32080329,7536686572332231,30116891,4486311854882406,1060664887163309876244,286342913289323791329,1310296995276997292949,1000⟩
theorem reN:dh2.Valid mh2 100000000 (346855658/308010091):=by
 constructor<;>norm_num[dh2,mh2,rat]
def mg3:aeH:=
 ⟨3,(3219/200),(179983597752/1332089297027),(95307986/24914673),(72420900145461/33302232425675),11,(1301723651533110/1000000000000000000),(3/100),Or.inl rfl,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dg3:nfu:=⟨1000000000000000000000,3825375753476676173915,2174656017643631204346,2318720675983719392775,24612050,9732525770162146,22587668,5981749139843208,1066247101689301093078,197696001603966473123,446240777872658682146,1000⟩
theorem reJ:dg3.Valid mg3 100000000 (1002473/866200):=by
 constructor<;>norm_num[dg3,mg3,rat]
def mh3:aeH:=
 ⟨4,(3219/200),(179983597752/1332089297027),(3389035031273/1149396914400),(96561200193948/33302232425675),11,(1301723651533110/1000000000000000000),(303/10000),Or.inr rfl,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dh3:nfu:=⟨1000000000000000000000,2948533260194212332748,2174656017643631204346,2318720675983719392775,31931245,7501662003514172,30116891,4486311854882406,1066247101689301093078,263594668805288630830,1047283087049877361838,1000⟩
theorem reO:dh3.Valid mh3 100000000 (346855658/308010091):=by
 constructor<;>norm_num[dh3,mh3,rat]
def mg4:aeH:=
 ⟨3,(10751/1000),(179983597752/1332089297027),(95307986/24914673),(241875457428969/166511162128375),11,(1565660251988667/1000000000000000000),(3/100),Or.inl rfl,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dg4:nfu:=⟨1000000000000000000000,3825375753476676173915,1452608067454903950166,1601578231279630024432,23916628,9457529879238536,22587668,5981749139843208,1102553584247769459543,132055278859536722743,159963768470549533883,1000⟩
theorem reK:dg4.Valid mg4 100000000 (1002473/866200):=by
 constructor<;>norm_num[dg4,mg4,rat]
def mh4:aeH:=
 ⟨4,(10751/1000),(179983597752/1332089297027),(3389035031273/1149396914400),(322500609905292/166511162128375),11,(1565660251988667/1000000000000000000),(303/10000),Or.inr rfl,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dh4:nfu:=⟨1000000000000000000000,2948533260194212332748,1452608067454903950166,1601578231279630024432,31029017,7289699941991699,30116891,4486311854882406,1102553584247769459543,176073705146048963657,375419185262749181095,1000⟩
theorem reP:dh4.Valid mh4 100000000 (346855658/308010091):=by
 constructor<;>norm_num[dh4,mh4,rat]
end ahk.Certificate.Interval
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
variable{C G:ℕ}{E z s δ b Q:ℚ}{N:Net Ω (Fin 5)}
local notation "unitC" => baw.avW.factor
namespace Lens
variable{τ ι ν:Type} [Fintype τ][Fintype ι][Fintype ν]
variable(l₀:Lens τ ι ν)
local notation "Fν" => Param Ω ν
local instance:Infinite (Param Ω ν):=Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
variable{x:ℚ}{j₀:ℕ}
open a6D.Sections (rpQ dG9 prev_le dG8 rpK rqD rqC rqE)
local notation "CapA" => (![3119999,276799] : Fin 2 → ℕ)
local notation "CapD" => (92151602049024 * ∏ i, ((CapA i:ℚ)+1))
private theorem tS5
  {d:ℕ→ℕ}{U₁ U₂:System}(o:(ι ⊕ ν) ≃ Fin 2)
  (hlim:l₀.lim=adu o CapA)
  (p:fyv l₀.u l₀.lim (fyZ Fν l₀.π U₁) (l₀.n+2) x d)
  (hd:69200*(l₀.n+1).factorial*finrank Ω U₁ ≤
     69200*(l₀.n+1).factorial*finrank Ω U₂ +
     103*(∏i,(gone o CapA i+1))*d (l₀.n+1)):
  reB U₁≤reB U₂+((l₀.n+2:ℕ):ℚ)*(103/69200)*ratio d (l₀.n+1):=by
 have hs:6*d 0*(∏i,(gone o CapA i+1)) =
  ((l₀.n+1)+1)*(l₀.n+1).factorial*(92151602049024*(∏i,(CapA i+1))):=by
  rw[p.volume,hlim,rqp o CapA,
   show(l₀.n+2).factorial=(l₀.n+1+1)*(l₀.n+1).factorial from Nat.factorial_succ _]
  ring
 have zz:=dG9 (p.d3a.positive 0 (Nat.zero_le _)) hd hs
  (Finset.prod_pos fun _ _=>Nat.succ_pos _)
 change reB U₁≤reB U₂+((l₀.n+1+1:ℕ):ℚ)*(103/69200)*ratio d (l₀.n+1)
 rw[Nat.cast_add,Nat.cast_one]
 simpa only[reB,ratio,Nat.cast_prod,Nat.cast_add,Nat.cast_one] using zz
theorem igi(hco:l₀.Coherent)
  (hbox:N.V j₀≤ba8 slots Ω 88021 28892 CapA)
  (hrank:x≤reB (N.V j₀))
  (targets:Finset (Ideal R))(hp:∀i∈targets,i.IsPrime):
  ∃L:ℕ→ℚ,L 0=x∧L 672=0∧ ∀k<672,
   L k≤L (k+1)∨ ∃(g:R) (V:System) (d:ℕ→ℕ),
   L k≤L (k+1)+((l₀.n+2:ℕ):ℚ)*(103/69200)*ratio d (l₀.n+1) ∧
   fyv l₀.u l₀.lim (fyZ Fν l₀.π V) (l₀.n+2) (reB V) d ∧
   g≠0∧V=aqm (N.V j₀) g∧(∀i∈targets,g∉i) ∧
   (∀f∈enlarge (fyZ Fν l₀.π V),
    (wt (fsQ l₀.u) f:ℚ)≤(1-(k:ℚ)/672)*88024 ∧
    (wt (fsP l₀.u) f:ℚ)≤(1-(k:ℚ)/672)*28896 ∧
    ∀i,(wt (fsT l₀.u i) f:ℚ)≤(1-(k:ℚ)/672)*((l₀.lim i:ℚ)+1)):=by
 obtain⟨o,hA,hlim⟩:=hco
 have hhlim:∀i,CapA i+1=3120000∨CapA i+1=276800:=by
  intro i;fin_cases i<;>decide
 let r:τ→ℕ:=fun x=>Sum.elim (fun i:Fin 3=> ![88,43,0] i)
  (fun j=>if CapA (o (.inl j))+1=3120000 then 4643 else 412) (l₀.u.symm x)
 have rx (i:Fin 3):r (rqG l₀.u i)= ![88,43,0] i:=by simp[r,rqG]
 have rs (i:ι):r (rqv l₀.u i) =
   if CapA (o (.inl i))+1=3120000 then 4643 else 412:=by simp[r,rqv]
 obtain⟨s,j,c,pair,mults,hg,hout,weights⟩:=rpQ l₀.e r targets hp
 let g:R:= ∏i∈s,a6D.Sections.factor (l₀.e (.inl (j i))) (c i)
 have gj:wt (fsQ slots) g=131:=by
  unfold g
  rw[weights _ (bcs slots),rqD hA r,rx,rx,rx];rfl
 have gi:wt (fsP slots) g=43:=by
  unfold g
  rw[weights _ (bcr slots),rqC hA r,rx,rx];rfl
 have gs (i:ι):wt (fsT slots (o (.inl i))) g =
   if CapA (o (.inl i))+1=3120000 then 4643 else 412:=by
  unfold g
  rw[weights _ (fy8 slots _),rqE hA r i]
  exact rs i
 let V:=fun k:ℕ=>aqm (N.V j₀) (g^k)
 let L:=fun k:ℕ=>if k=0 then x else reB (V k)
 refine⟨L,if_pos rfl,?_,?_⟩
 · have hzero:V 672= ⊥ := (hA.rpN hhlim hg gj gi gs hbox (le_refl 672)).2.1 rfl
   change reB (V 672)=0
   rw[hzero,reB,finrank_bot,Nat.cast_zero,mul_zero,zero_div]
 intro k hk
 by_cases h:L k≤L (k+1)
 · exact Or.inl h
 right
 have hL:L k≤reB (V k):=by
  by_cases he:k=0
  · subst k
    have hz:V 0=N.V j₀:=by
     ext f
     change g^0*f∈N.V j₀↔f∈N.V j₀
     simp
    simpa only[L,if_pos rfl,hz] using hrank
  simp[L,he]
 have hN:L (k+1)=reB (V (k+1)):=by simp[L]
 have hM:0<reB (V k):=by
  apply lt_of_le_of_lt _ ((lt_of_not_ge h).trans_le hL)
  rw[hN]
  unfold reB
  exact div_nonneg (by positivity) (by positivity)
 obtain⟨hv,_,hfit⟩:=hA.rpN hhlim hg gj gi gs hbox hk.le
 letI:=(fyC slots Ω 88021 28892 CapA).2
 letI:Module.Finite Ω (V k):=Submodule.finiteDimensional_of_le hv
 let _:LinearOrder τ:=LinearOrder.lift' (Fintype.equivFin τ) (Fintype.equivFin τ).injective
 obtain⟨d,hd⟩:=hA.data MonomialOrder.lex l₀.card hv hM le_rfl
 have discountAB (a b:ℕ) (h₁:a*(88+43+0)≤b*88024)
   (h₂:a*(43+2*0)≤b*28896)
   (h₃:∀i,a*(if CapA (o (.inl i))+1=3120000 then 4643 else 412)≤b*(CapA (o (.inl i))+1)):
   a*(l₀.n+1).factorial*finrank Ω (V k) ≤
    a*(l₀.n+1).factorial*finrank Ω (aqm (V k) g) +
    b*(∏i,(gone o CapA i+1))*d (l₀.n+1):=by
  have hab:=a6D.Sections.balanced l₀.u (adu o CapA) s j
   (fun i=>algebraMap Ω Fν (c i)) (a:=a) (b:=b)
   (by rw[mults,mults,mults,rx,rx,rx];exact h₁)
   (by rw[mults,mults,rx,rx];exact h₂)
   (by intro i;rw[mults,rs];exact h₃ i)
  exact hA.rpW (n:=l₀.n+1) (a:=a) (b:=b)
   (V:=V k) (H:=fy4 l₀.u Fν (adu o CapA)) (d:=d)
   MonomialOrder.lex hv s j c l₀.card hd.d3a pair hab
 have dh:=discountAB 69200 103 (by decide) (by decide)
  (by intro i;rcases hhlim (o (.inl i)) with hi|hi<;>rw[hi]<;>decide)
 have hnext:aqm (V k) g=V (k+1):=by
  ext f
  change g^k*(g*f)∈N.V j₀↔g^(k+1)*f∈N.V j₀
  rw[pow_succ,mul_assoc]
 change 69200*(l₀.n+1).factorial*finrank Ω (V k) ≤
  69200*(l₀.n+1).factorial*finrank Ω (aqm (V k) g) +
  103*(∏i,(gone o CapA i+1))*d (l₀.n+1) at dh
 rw[hnext] at dh
 have p:fyv l₀.u l₀.lim (fyZ Fν l₀.π (V k))
   (l₀.n+2) (reB (V k)) d:=by rw[hlim];exact hd
 have step:=l₀.tS5 o hlim p dh
 refine⟨g^k,V k,d,?_,p,pow_ne_zero k hg,rfl,?_,?_⟩
 · rw[hN]
   exact hL.trans step
 · exact fun i hi z=>hout i hi ((hp i hi).mem_of_pow_mem k z)
 rw[hlim]
 exact hfit
end Lens
local instance tS6:Infinite (Generic 1):=
 Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
variable{p:Projection}
local notation "ClkA" => baw.avW.baD.aEO
lemma Projection.rSz.axa(d:p.rSz N C z s δ b)
  (hQ:Q≤d.aKV){j:ℕ}{level x:ℚ}
  (hbox:N.V j≤ba8 slots Ω 88021 28892 ClkA)
  (hrank:x≤Lens.reB (N.V j))
  (hj:j≤N.T)(he:(j:ℚ)/unitC C=level)(hu:z<level):
  hJz x (level-z) s δ b Q:=by
 let targets:=d.U.image (fun i=>(p.image (d.M i)).comap p.π)
 have hprime:∀J∈targets,J.IsPrime:=by
  intro J hJ
  obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp hJ
  exact(d.site i hi level).prime.comap _
 obtain⟨L,h₀,h₁,hst⟩:=p.lens.igi ⟨p.o,p.h,rfl⟩ (N:=N) (j₀:=j)
  hbox hrank targets hprime
 refine⟨L,h₀,h₁,fun k hk=> ?_⟩
 rcases hst k hk with drop|⟨g,V,a,hl,ha,hg,hsub,hout,hfit⟩
 · exact .inl drop
 refine .inr ⟨ratio a 1,ratio a 2,ratio a 3,?_,?_⟩
 · change L k≤L (k+1)+((4:ℕ):ℚ)*(103/69200)*ratio a 3 at hl
   simpa only[Nat.cast_ofNat] using hl
 have hc:fyv fyS (adu p.o ClkA)
   (fyZ (Generic 1) p.π V) 4 (Lens.reB V) a:=ha
 have hh:hJC (level-z) s δ b d.aKV (1-(k:ℚ)/672)
   (ratio a 1) (ratio a 2) (ratio a 3):=by
  refine d.hE4.tS4 (L:=fun i=>p.image (d.M i))
   (q:=d.q) (k:=d.k) (ℓ:=d.ℓ) hj hc he hu d.gap d.pos d.wide d.base
   d.anti ?_ d.small d.nonneg d.fsB hg hsub.le ?_ ?_ ?_ hfit
  · intro i hi
    rw[hc.volume]
    exact d.site i hi _
  · intro i hi
    exact hout _ (Finset.mem_image_of_mem _ hi)
  · have hkk:(k:ℚ)<672:=by exact_mod_cast hk
    linarith only[hkk]
  · exact sub_le_self _ (by positivity)
 obtain⟨hx,hy,hz,hzy,hu₀,hu₁,hpos⟩:=hh
 have hs:=d.gap
 have hp:=d.pos
 have ht:=sub_pos.mpr hu
 refine⟨hx,hy,hz,hzy,hu₀,hu₁,le_trans ?_ hpos⟩
 gcongr
end ahk.Geo
end
end
