import ProximityPrize.SubmissionLower.ShiftChain20
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
/-! The filtration by powers of X²Y. No generic point is needed for the filtration. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Shift
open Module Submodule Finset
variable{K L E:Type*} [Field K][Field L][Field E][Algebra K L][Algebra K E]
  [Algebra L E][IsScalarTower K L E]{l w i j n t a b d:ℕ}{x y s:E}{z:L}
def aS6(l w i:ℕ):Finset (ℕ×ℕ):=
 ((range (l+1)) ×ˢ (range (w+1))).filter fun p=>p.1+p.2+3*i≤l∧p.2+i≤w
@[simp] theorem stair_mem {u v:ℕ}:(u,v)∈aS6 l w i↔u+v+3*i≤l∧v+i≤w:=by
 simp only[aS6,mem_filter,mem_product,mem_range]
 omega
def first(l w i:ℕ):=(aS6 l w i).filter fun p=>p.1<2∨p.2=0
@[simp] theorem m37 {u v:ℕ}:
  (u,v)∈first l w i↔(u+v+3*i≤l∧v+i≤w)∧(u<2∨v=0):=by
 simp[first]
theorem t9Q(l w i:ℕ):
  (first l w i).card+(aS6 l w (i+1)).card=(aS6 l w i).card:=by
 unfold first
 refine Eq.trans ?_ (card_filter_add_card_filter_not (s:=aS6 l w i) (fun p=>p.1<2∨p.2=0))
 congr 1
 refine card_bij' (fun p _=>(p.1+2,p.2+1)) (fun p _=>(p.1-2,p.2-1)) ?_ ?_ ?_ ?_
 · rintro ⟨a,b⟩ h
   rw[stair_mem] at h
   simp only[mem_filter,stair_mem]
   omega
 · rintro ⟨a,b⟩ h
   simp only[mem_filter,stair_mem] at h
   exact stair_mem.mpr (by dsimp<;>omega)
 · rintro ⟨a,b⟩ _;simp
 · rintro ⟨a,b⟩ h
   simp only[mem_filter,stair_mem] at h
   exact Prod.ext (by dsimp<;>omega) (by dsimp<;>omega)
theorem t8R(hw:w≤l):
  2*(aS6 l w 0).card=(w+1)*(2*l+2-w):=by
 have h:(aS6 l w 0).card=((range (w+1)).sigma
   (fun v=>range (l+1-v))).card:=by
  refine card_bij' (fun p _=>⟨p.2,p.1⟩) (fun p _=>(p.2,p.1)) ?_ ?_ ?_ ?_
  · rintro ⟨u,v⟩ h
    simp only[stair_mem] at h
    simp only[mem_sigma,mem_range]
    omega
  · rintro ⟨v,u⟩ h
    simp only[mem_sigma,mem_range] at h
    exact stair_mem.mpr (by dsimp<;>omega)
  · rintro ⟨u,v⟩ _;rfl
  · rintro ⟨v,u⟩ _;rfl
 rw[h,card_sigma]
 simp only[card_range]
 clear h
 induction w with
 | zero=>simp;ring
 | succ w ih=>
  rw[sum_range_succ,Nat.left_distrib,ih (by omega)]
  have h₀:=Nat.sub_add_cancel (show w≤2*l+2 by omega)
  have h₁:=Nat.sub_add_cancel (show w+1≤l+1 by omega)
  have h₂:=Nat.sub_add_cancel (show w+1≤2*l+2 by omega)
  nlinarith
def label(p:first l w i):Fin (l+2*w-5*i+1):=
 ⟨p.val.1+2*(w-i-p.val.2),by
  obtain⟨⟨u,v⟩,hp⟩:=p
  rw[m37] at hp
  dsimp
  omega⟩
theorem r5T:Function.Injective (@label l w i):=by
 rintro ⟨⟨u,v⟩,h⟩ ⟨⟨m,n⟩,g⟩ e
 have he:=congrArg Fin.val e
 dsimp[label] at he
 rw[m37] at h g
 apply Subtype.ext
 exact Prod.ext (by dsimp<;>omega) (by dsimp<;>omega)
def ag9(K:Type*)[Field K]{E:Type*} [Field E][Algebra K E]
  (x y s:E)(l w i t:ℕ):Submodule K E:=
 span K (Set.range (fun p: ↥(aS6 l w i)×Fin t=>
  x^p.1.val.1*y^p.1.val.2*s^p.2.val))
instance t9N (x y s:E) (l w i t:ℕ):Module.Finite K (ag9 K x y s l w i t):=
 Module.Finite.span_of_finite K (Set.finite_range _)
theorem art{u v k:ℕ}(hu:u+v+3*i≤l)(hv:v+i≤w)(hk:k<t):
  x^u*y^v*s^k∈ag9 K x y s l w i t:=
 Submodule.subset_span ⟨(⟨(u,v),stair_mem.mpr ⟨hu,hv⟩⟩,⟨k,hk⟩),rfl⟩
theorem t9O:
  ag9 K x y s l w (i+1) t≤ag9 K x y s l w i t:=by
 apply Submodule.span_le.mpr
 rintro _ ⟨⟨⟨⟨u,v⟩,h⟩,k⟩,rfl⟩
 rw[stair_mem] at h
 exact art (by dsimp<;>omega) (by dsimp<;>omega) k.isLt
theorem t9P(u:E)(hu:u∈ag9 K x y s l w (i+1) t):
  (x^2*y)*u∈ag9 K x y s l w i t:=by
 have h:ag9 K x y s l w (i+1) t ≤
   (ag9 K x y s l w i t).comap (LinearMap.mulLeft K (x^2*y)):=by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨⟨⟨a,b⟩,h⟩,k⟩,rfl⟩
  rw[stair_mem] at h
  change x^2*y*(x^a*y^b*s^k.val)∈ag9 K x y s l w i t
  rw[show x^2*y*(x^a*y^b*s^k.val)=x^(a+2)*y^(b+1)*s^k.val by ring]
  exact art (by omega) (by omega) k.isLt
 exact h hu
def lL3(x y s:E)(l w i t:ℕ)(p: ↥(first l w i)×Fin t):=
 x^p.1.val.1*y^p.1.val.2*s^p.2.val
theorem t9R(hz:Transcendental K z)(he:algebraMap L E z=x^2*y):
  finrank K (ag9 K x y s l w (i+1) t) +
    finrank L (span L (Set.range (lL3 x y s l w i t))) ≤
    finrank K (ag9 K x y s l w i t):=by
 refine lML hz t9O ?_ _ ?_
 · rw[he]
   exact t9P
 rintro ⟨⟨⟨a,b⟩,h⟩,k⟩
 rw[m37] at h
 exact art h.1.1 h.1.2 k.isLt
end ahk.Shift
end
end
section
/-! Linear rank bound for the shifted section family, using integer losses. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Shift
open Module Submodule Finset
variable{K L E:Type*} [Field K][Field L][Field E][Algebra K L][Algebra K E]
  [Algebra L E][IsScalarTower K L E]{l w i j n t a b d:ℕ}{x y s:E}{z:L}
theorem bkN(hz:Transcendental K z)(he:algebraMap L E z=x^2*y)
  (l w i t:ℕ)(s:E):
  (first l w i).card*t+finrank L (fuK L x s (l+2*w-5*i+1) t) ≤
   (l+2*w-5*i+1)*t+finrank L (span L (Set.range (lL3 x y s l w i t))):=by
 let m:=l+2*w-5*i+1
 let v:Fin m×Fin t→E:=fun p=>x^p.1.val*s^p.2.val
 let f: ↥(first l w i)×Fin t→Fin m×Fin t:=fun p=>(label p.1,p.2)
 have hf:Function.Injective f:=by
  rintro ⟨p,k⟩ ⟨q,h⟩ e
  have he₁:=congrArg Prod.fst e
  have he₂:=congrArg Prod.snd e
  exact Prod.ext (r5T he₁) he₂
 have hw:finrank L (span L (Set.range (v ∘ f))) ≤
   finrank L (span L (Set.range (lL3 x y s l w i t))):=by
  apply rescale _ _ (x^(2*(w-i)))
  rintro ⟨⟨⟨u,r⟩,h⟩,k⟩
  rw[m37] at h
  have hn:algebraMap L E z≠0:=
   (map_ne_zero_iff _ (algebraMap L E).injective).mpr (fun h=>hz (h.symm ▸ isAlgebraic_zero))
  refine⟨(z^r)⁻¹,?_⟩
  simp only[v,f,Function.comp_apply,label,lL3,Algebra.smul_def,map_inv₀,map_pow]
  rw[←inv_mul_cancel_left₀ (pow_ne_zero r hn)
    (x^(u+2*(w-i-r))*s^k.val)]
  congr 1
  rw[he,mul_pow,←pow_mul,pow_add,
   show 2*(w-i)=2*(w-i-r)+2*r by omega,pow_add]
  ring
 have h:=t68 (K:=L) v f hf
 rw[Fintype.card_prod,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Fintype.card_fin] at h
 exact h.trans (Nat.add_le_add_left hw _)
def ajE(l w b t d i:ℕ):=(l+2*w+b)*t-(d+5*i*t)
theorem bbe(hz:Transcendental K z)(he:algebraMap L E z=x^2*y)
  (hr:∀a,(a+1)*t≤finrank L (fuK L x s (a+1) t)+((a+b)*t-d))
  (l w i:ℕ):
  (aS6 l w i).card*t+finrank K (ag9 K x y s l w (i+1) t) ≤
   (aS6 l w (i+1)).card*t+finrank K (ag9 K x y s l w i t)+ajE l w b t d i:=by
 have h₀:=t9R (l:=l) (w:=w) (i:=i) (s:=s) (t:=t) hz he
 by_cases hi:5*i≤l+2*w
 · have h₁:=hr (l+2*w-5*i)
   have h₂:=bkN hz he l w i t s
   have ht:(l+2*w-5*i+b)*t-d=ajE l w b t d i:=by
    unfold ajE
    rw[show l+2*w-5*i+b=l+2*w+b-5*i by omega,Nat.sub_mul]
    omega
   rw[ht] at h₁
   rw[←t9Q l w i,Nat.add_mul]
   omega
 have h₁:aS6 l w i= ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  rintro ⟨u,v⟩ h
  rw[stair_mem] at h
  omega
 rw[h₁,card_empty,Nat.zero_mul]
 omega
/-- The upper bound uses a finite sum. Any terms beyond w may be added since
they are nonnegative. -/
theorem dRb(hz:Transcendental K z)(he:algebraMap L E z=x^2*y)
  (hr:∀a,(a+1)*t≤finrank L (fuK L x s (a+1) t)+((a+b)*t-d))
  (hw:w≤l):
  (w+1)*(2*l+2-w)*t≤2*(finrank K (ag9 K x y s l w 0 t) +
   ∑i∈range (w+1),ajE l w b t d i):=by
 have aux:∀n,(aS6 l w 0).card*t+finrank K (ag9 K x y s l w n t) ≤
   (aS6 l w n).card*t+finrank K (ag9 K x y s l w 0 t) +
    ∑i∈range n,ajE l w b t d i:=by
  intro n
  induction n with
  | zero=>simp
  | succ n ih=>
   rw[sum_range_succ]
   have h:=bbe hz he hr l w n
   omega
 have e:aS6 l w (w+1)= ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  rintro ⟨u,v⟩ h
  rw[stair_mem] at h
  omega
 have h:=aux (w+1)
 rw[e,card_empty,Nat.zero_mul] at h
 rw[←t8R hw,Nat.mul_assoc]
 omega
/-- The two maps may be the projections from a product of two function fields.
No regularity of the curve inside the surface is assumed. -/
theorem t9V{R C:Type*} [CommRing R][Field C][Algebra L R][Algebra L C]
  (f:R →ₐ[L] C)(g:R →ₐ[L] E){X S P:R}
  (hz:Transcendental K z)(he:algebraMap L E z=(g X)^2*y)
  (hb:0<b)(ht:0<t)
  (hs:∀n,LinearIndependent L
   (fun i:Fin n×Fin t=>(f X)^i.1.val*(f S)^i.2.val))
  (hu:∀n,LinearIndependent L
   (fun i:Fin b×Fin n=>(f X)^i.1.val*(f S)^i.2.val))
  (hP:P∈fuK L X S (b+1) 1)(hH:P*S^t∈fuK L X S (b+1) t)
  (hp:f P≠0)(n:ℕ)(hw:w≤l):
  (w+1)*(2*l+2-w)*t≤2*(finrank K (ag9 K (g X) y (g S) l w 0 t) +
   ∑i∈range (w+1),ajE l w b t (finrank L (fuK L (g X) (g S) b n)) i):=
 dRb hz he (fun a=>t64 f g hb ht (hs (a+1)) hu hP hH hp n) hw
end ahk.Shift
end
end
