import ProximityPrize.SubmissionLower.ShiftGrowth20
/-! Ranks of finite rectangles in two elements of a commutative algebra.
The two algebra maps used below evaluate at the surface and on the curve. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Shift
open Module LinearMap Submodule
variable{K R C E:Type*} [Field K][CommRing R][Algebra K R]
 [Field C][Algebra K C][Field E][Algebra K E]
 {x y p:R}{m n t a b:ℕ}
def fuK(K:Type*)[Field K]{R:Type*} [CommRing R][Algebra K R]
  (x y:R)(n t:ℕ):Submodule K R:=
 span K (Set.range (fun v:Fin n×Fin t=>x^v.1.val*y^v.2.val))
instance t9s (x y:R) (n t:ℕ):Module.Finite K (fuK K x y n t):=
 Module.Finite.span_of_finite K (Set.finite_range _)
theorem t9w{V:Submodule K R}(h:∀i<n, ∀j<t,x^i*y^j∈V):
  fuK K x y n t≤V:=
 Submodule.span_le.mpr (Set.range_subset_iff.mpr (fun v=>h _ v.1.isLt _ v.2.isLt))
theorem t8n{i j:ℕ}(hi:i<n)(hj:j<t):x^i*y^j∈fuK K x y n t:=
 Submodule.subset_span ⟨(⟨i,hi⟩,⟨j,hj⟩),rfl⟩
theorem t9y{i:ℕ}(hi:i<n)(ht:0<t):x^i∈fuK K x y n t:=by
 simpa using (t8n (K:=K) (x:=x) (y:=y) hi ht)
theorem t9x(hn:n≤m):fuK K x y n t≤fuK K x y m t:=
 t9w fun _ hi _ hj=>t8n (lt_of_lt_of_le hi hn) hj
theorem mHN(f:R →ₐ[K] C):
  (fuK K x y n t).map f.toLinearMap=fuK K (f x) (f y) n t:=by
 unfold fuK
 rw[Submodule.map_span, ←Set.range_comp]
 simp[Function.comp_def,map_mul,map_pow]
theorem t9z:finrank K (fuK K x y n t)≤n*t:=by
 unfold fuK
 exact(t69 _).trans_eq (by simp)
theorem nrm{i:ℕ}(hp:p∈fuK K x y n t)(hm:i+n≤ m):
  x^i*p∈fuK K x y m t:=by
 have h:fuK K x y n t≤(fuK K x y m t).comap (LinearMap.mulLeft K (x^i)):=by
  apply t9w
  intro j hj k hk
  rw[Submodule.mem_comap,LinearMap.mulLeft_apply,←mul_assoc,←pow_add]
  exact t8n (by omega) hk
 exact h hp
/-- A fixed nonzero multiplier in a field preserves all independent columns. -/
theorem t9v{ι:Type*}{z:C}(hz:z≠0){v:ι→ C}
  (h:LinearIndependent K v):LinearIndependent K (fun i=>z*v i):=
 h.map' (LinearMap.mulLeft K z) (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hz))
theorem t9A(f:R →ₐ[K] C)
  (hu:LinearIndependent K (fun i:Fin a=>f x^i.val))
  (hG:p∈fuK K x y (b+1) 1)(hP:p*y^t∈fuK K x y (b+1) t)
  (hne:f (p*y^t)≠0):
  finrank K (expand y (fuK K x y (a+b) t))≤finrank K (fuK K x y (a+b) t)+b:=by
 let V:=fuK K x y (a+b) t
 let L:=fuK K x y (a+b) 1
 let Z:=L.map (LinearMap.mulLeft K (y^t))
 have hx:expand y V≤V⊔Z:=by
  refine sup_le le_sup_left (Submodule.map_le_iff_le_comap.mpr ?_)
  apply t9w
  intro i hi j hj
  rw[Submodule.mem_comap,LinearMap.mulLeft_apply,←mul_assoc,mul_comm y,mul_assoc,←pow_succ']
  by_cases he:j+1<t
  · exact mem_sup_left (t8n hi he)
  rw[show j+1=t by omega,mul_comm]
  exact mem_sup_right (Submodule.mem_map.mpr ⟨_,t9y hi (by decide),rfl⟩)
 let w:Fin a→R:=fun i=>x^i.val*(p*y^t)
 have hw:∀i,w i∈(V⊓Z:Submodule K R):=by
  intro i
  have hi:i.val+(b+1)≤a+b:=by omega
  refine⟨nrm hP hi,Submodule.mem_map.mpr ⟨_,nrm hG hi,?_⟩⟩
  simp only[w,mulLeft_apply]
  ring
 have hi:LinearIndependent K w:=by
  apply LinearIndependent.of_comp f.toLinearMap
  change LinearIndependent K (fun i:Fin a=>f (x^i.val*(p*y^t)))
  simp only[map_mul f (x^_) _,map_pow]
  simpa only[mul_comm] using t9v hne hu
 have h₁:=t72 hi hw
 rw[Fintype.card_fin] at h₁
 have h₂:finrank K Z≤a+b:=
  (Submodule.finrank_map_le _ L).trans (t9z.trans_eq (Nat.mul_one _))
 have h₃:=Submodule.finrank_sup_add_finrank_inf_eq V Z
 exact(Submodule.finrank_mono hx).trans (show finrank K (V⊔Z:Submodule K R)≤finrank K V+b by omega)
theorem t9t(f:R →ₐ[K] C)(g:R →ₐ[K] E)
  (V:Submodule K R)[Module.Finite K V]
  (h:finrank K (V.map g.toLinearMap)<finrank K (V.map f.toLinearMap)):
  ∃z∈V,g z=0∧f z≠0:=by
 by_contra! he
 have hsub:V⊓LinearMap.ker g.toLinearMap≤V⊓LinearMap.ker f.toLinearMap:=
  fun z hz=>⟨hz.1,he z hz.1 hz.2⟩
 have h₁:=Submodule.finrank_mono hsub
 have h₂:=dUF f.toLinearMap V
 have h₃:=dUF g.toLinearMap V
 omega
theorem t9u(f:R →ₐ[K] C)(g:R →ₐ[K] E){r:R}
  (hu:∀j,LinearIndependent K
   (fun i:Fin b×Fin j=>(f x)^i.1.val*(f y)^i.2.val))
  (hr:r∈fuK K x y (a+1) t)(hg:g r=0)(hf:f r≠0):
  let M:=fuK K x y (a+b) t⊓LinearMap.ker g.toLinearMap
  finrank K M+b≤finrank K (expand y M):=by
 let v:Fin b→R:=fun i=>x^i.val*r
 apply ai0 v
 · intro i
   exact⟨nrm hr (by omega),show g (x^i.val*r)=0 by rw[map_mul,hg,mul_zero]⟩
 · intro j
   apply LinearIndependent.of_comp f.toLinearMap
   change LinearIndependent K (fun i:Fin b×Fin j=>f (y^i.2.val*(x^i.1.val*r)))
   simpa only[map_mul,map_pow,mul_comm,mul_left_comm,mul_assoc] using t9v hf (hu j)
theorem t9B(g:R →ₐ[K] E)(ht:0<t)
  (h:∀e∈(fuK K x y (a+b) t).map g.toLinearMap,
   g y*e∈(fuK K x y (a+b) t).map g.toLinearMap) (n:ℕ):
  fuK K (g x) (g y) b n≤(fuK K x y (a+b) t).map g.toLinearMap:=by
 apply t9w
 intro i hi j hj
 clear hj
 induction j with
 | zero=>
  rw[pow_zero,mul_one,mHN]
  exact t9y (by omega) ht
 | succ j ih=>
  rw[pow_succ',←mul_assoc,mul_comm (g x^i) (g y),mul_assoc]
  exact h _ ih
/-- If a genuine relation on the curve exists inside the left rectangle,
it costs at most b extra columns to span every power of the second variable. -/
theorem t64(f:R →ₐ[K] C)(g:R →ₐ[K] E)(hb:0<b)(ht:0<t)
  (hs:LinearIndependent K
   (fun i:Fin (a+1)×Fin t=>(f x)^i.1.val*(f y)^i.2.val))
  (hu:∀j,LinearIndependent K
   (fun i:Fin b×Fin j=>(f x)^i.1.val*(f y)^i.2.val))
  (hG:p∈fuK K x y (b+1) 1)(hP:p*y^t∈fuK K x y (b+1) t)
  (hp:f p≠0)(n:ℕ):
  (a+1)*t≤finrank K (fuK K (g x) (g y) (a+1) t) +
   ((a+b)*t-finrank K (fuK K (g x) (g y) b n)):=by
 let L:=fuK K x y (a+1) t
 let V:=fuK K x y (a+b) t
 have hL:finrank K (L.map f.toLinearMap)=(a+1)*t:=by
  unfold L
  rw[mHN]
  simpa[fuK] using finrank_span_eq_card hs
 rw[←mHN (x:=x) (y:=y) g]
 change (a+1)*t≤finrank K (L.map g.toLinearMap)+_
 by_cases h:(a+1)*t≤finrank K (L.map g.toLinearMap)
 · exact h.trans (Nat.le_add_right _ _)
 obtain⟨r,hr,hg,hf⟩:=t9t f g L (by omega)
 have hy:f y≠0:=by
  simpa using (hu 2).ne_zero (⟨0,hb⟩,⟨1,by decide⟩)
 have hx:LinearIndependent K (fun i:Fin a=>(f x)^i.val):=by
  let j:Fin a→Fin (a+1)×Fin t:=fun i=>(i.castSucc,⟨0,ht⟩)
  have hj:Function.Injective j:=fun _ _ he=>Fin.ext (congrArg (fun v=>v.1.val) he)
  simpa[j,Function.comp_def] using hs.comp j hj
 have hne:f (p*y^t)≠0:=by rw[map_mul,map_pow];exact mul_ne_zero hp (pow_ne_zero _ hy)
 have hs₀:=t9A f hx hG hP hne
 have he:=aAn g hs₀ (t9u f g hu hr hg hf)
 have hl:finrank K (fuK K (g x) (g y) b n)≤finrank K (V.map g.toLinearMap):=
  Submodule.finrank_mono (t9B g ht he n)
 have hp₀:L≤V:=t9x (by omega)
 have hv:=Submodule.finrank_mono (inf_le_inf hp₀ (le_refl (LinearMap.ker g.toLinearMap)))
 have hx₀:finrank K V≤(a+b)*t:=t9z
 have hx₁:=Submodule.finrank_map_le f.toLinearMap L
 have hr₀:=dUF g.toLinearMap L
 have hr₁:=dUF g.toLinearMap V
 omega
end ahk.Shift
