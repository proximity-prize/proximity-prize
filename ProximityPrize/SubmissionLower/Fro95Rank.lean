import ProximityPrize.SubmissionLower.HigherCurve

/-! A rank bound for two commuting p-nilpotent maps. Each successive
derivative has image in the kernel of the first map, and is killed by
a decreasing power of the second. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
namespace Fro95
open Module
noncomputable section
variable {K E:Type*} [Field K] [AddCommGroup E] [Module K E]

theorem rank_split (V:Submodule K E) [Module.Finite K V] (f:E →ₗ[K] E)
    {u v:ℕ} (h1:finrank K (V.map f)≤u) (h2:finrank K (V ⊓ LinearMap.ker f:Submodule K E)≤v):
    finrank K V≤u+v:=by
  let g:=f.domRestrict V
  have eq:g.range=V.map f:=by
    simp [g,LinearMap.domRestrict,LinearMap.range_comp]
  let a:g.ker →ₗ[K] (V ⊓ LinearMap.ker f:Submodule K E):={
    toFun x:=⟨x.val.val,x.val.property,LinearMap.mem_ker.mp x.property⟩
    map_add' _ _:=rfl
    map_smul' _ _:=rfl}
  letI:Module.Finite K (V ⊓ LinearMap.ker f:Submodule K E):=
    Module.Finite.of_injective (Submodule.inclusion inf_le_left) (Submodule.inclusion_injective _)
  have hi:Function.Injective a:=fun _ _ h=>Subtype.ext (Subtype.ext (congrArg (fun z:(V ⊓ LinearMap.ker f:Submodule K E)=>z.val) h))
  rw [←g.finrank_range_add_finrank_ker,eq]
  exact Nat.add_le_add h1 ((LinearMap.finrank_le_finrank_of_injective hi).trans h2)

variable {A:Submodule K E} {X Y:E →ₗ[K] E} {N p:ℕ}
structure Sector (A:Submodule K E) (X Y:E →ₗ[K] E) (N p:ℕ):Prop where
  com:Function.Commute X Y
  xkeep:∀ z∈A,X z∈A
  ykeep:∀ z∈A,Y z∈A
  xnil:∀ z:E,X^[p] z=0
  ynil:∀ z:E,Y^[p] z=0
  bound:∀ (V:Submodule K E),Module.Finite K V → V≤A →
    (∀ z∈V,X z=0) → (∀ z∈V,Y z=0) → finrank K V≤N

theorem Sector.first (S:Sector A X Y N p) (V:Submodule K E) [Module.Finite K V] (hv:V≤A)
    (hx:∀ z∈V,X z=0) (k:ℕ) (hy:∀ z∈V,Y^[k] z=0):finrank K V≤k*N:=by
  induction k generalizing V with
  | zero =>
    have hz:V=⊥:=eq_bot_iff.mpr (fun z hz=>hy z hz)
    simp [hz]
  | succ k ih =>
    rw [Nat.succ_mul]
    apply rank_split V Y
    · have h:V.map Y ≤ A:=by rintro _ ⟨z,hz,rfl⟩;exact S.ykeep z (hv hz)
      apply ih _ h
      · rintro _ ⟨z,hz,rfl⟩
        rw [S.com z,hx z hz,map_zero]
      · rintro _ ⟨z,hz,rfl⟩
        simpa only [Function.iterate_succ_apply] using hy z hz
    · letI:Module.Finite K (V ⊓ LinearMap.ker Y:Submodule K E):=
        Module.Finite.of_injective (Submodule.inclusion inf_le_left) (Submodule.inclusion_injective _)
      exact S.bound _ inferInstance (inf_le_left.trans hv) (fun z h=>hx z h.1)
        (fun z h=>LinearMap.mem_ker.mp h.2)

theorem nil_le (f:E →ₗ[K] E) (h:∀ z:E,f^[p] z=0) {i:ℕ} (hi:p≤ i) (z:E):f^[i] z=0:=by
  rw [←Nat.sub_add_cancel hi,Function.iterate_add_apply,h]
  exact Function.iterate_fixed (show f 0=0 from map_zero _) _

theorem stays (f:E →ₗ[K] E) (h:∀ z∈A,f z∈A) {z:E} (hz:z∈A) (i:ℕ):f^[i] z∈A:=by
  induction i with
  | zero=>exact hz
  | succ i ih=>rw [Function.iterate_succ_apply'];exact h _ ih

theorem Sector.tail (S:Sector A X Y N p) {s:ℕ} (hp:p≤s) (k:ℕ) (hk:k≤p)
    (V:Submodule K E) [Module.Finite K V] (hv:V≤A)
    (sep:∀ z∈V,(∀ i j:ℕ,i+j=s → X^[i] (Y^[j] z)=0) → z=0)
    (done:∀ z∈V,∀i j:ℕ,i+j=s → s-p+k< i → X^[i] (Y^[j] z)=0):
    2*finrank K V≤k*(k+1)*N:=by
  induction k generalizing V with
  | zero=>
    have h:V=⊥:=by
      apply eq_bot_iff.mpr
      intro z hz
      apply sep z hz
      intro i j ij
      by_cases hj:p≤j
      · rw [nil_le _ S.ynil hj]
        exact Function.iterate_fixed (show X 0=0 from map_zero _) _
      exact done z hz i j ij (by omega)
    simp [h]
  | succ k ih =>
    let i:=s-p+(k+1)
    let j:=p-(k+1)
    have hij:i+j=s:=by unfold i j;omega
    let f:E →ₗ[K] E:=((X:Module.End K E)^i).comp ((Y:Module.End K E)^j)
    have he (z:E):f z=X^[i] (Y^[j] z):=by simp [f,Module.End.pow_apply]
    have im : finrank K (V.map f)≤(k+1)*N:=by
      have h:V.map f≤A:=by
        rintro _ ⟨z,hz,rfl⟩
        rw [he]
        exact stays X S.xkeep (stays Y S.ykeep (hv hz) j) i
      apply S.first _ h
      · rintro _ ⟨z,hz,rfl⟩
        rw [he,←Function.iterate_succ_apply' (X:E→E) i]
        by_cases q:j=0
        · exact nil_le _ S.xnil (by omega) _
        have hh:=done z hz (i+1) (j-1) (by omega) (by unfold i;omega)
        have eq:(Y:E→E)^[j] z=Y (Y^[j-1] z):=by
          rw [←Function.iterate_succ_apply' (Y:E→E),show (j-1).succ=j by omega]
        rw [eq,(S.com.iterate_left _),hh,map_zero]
      · rintro _ ⟨z,hz,rfl⟩
        rw [he,(S.com.symm.iterate_left _).iterate_right _,←Function.iterate_add_apply,
          show k+1+j=p by unfold j;omega,S.ynil]
        exact Function.iterate_fixed (show X 0=0 from map_zero _) _
    let B:=V ⊓ LinearMap.ker f
    letI :Module.Finite K B:=
      Module.Finite.of_injective (Submodule.inclusion inf_le_left) (Submodule.inclusion_injective _)
    have recu:2*finrank K B≤k*(k+1)*N:=by
      refine ih (by omega) B (inf_le_left.trans hv) (fun z h=>sep z h.1) ?_
      intro z hz a b ab ha
      rcases lt_or_ge i a with c|c
      · exact done z hz.1 _ _ ab c
      have q:a=i:=by unfold i at *;omega
      rw [q,show b=j by omega,←he]
      exact LinearMap.mem_ker.mp hz.2
    have ans:=rank_split V f im (le_refl (finrank K B))
    rw [show (k+1)*(k+1+1)*N=k*(k+1)*N+2*((k+1)*N) by ring]
    omega

theorem Sector.rank (S:Sector A X Y N p) {s:ℕ} (hp:p≤s)
    (V:Submodule K E) [Module.Finite K V] (hv:V≤A)
    (sep:∀ z∈V,(∀ i j:ℕ,i+j=s → X^[i] (Y^[j] z)=0) → z=0):
    2*finrank K V≤(2*p-1-s)*(2*p-s)*N:=by
  by_cases h:s<2*p
  · have eq:2*p-s=(2*p-1-s)+1:=by omega
    rw [eq]
    apply S.tail hp _ (by omega) V hv sep
    intro z _ i j ij hi
    exact nil_le _ S.xnil (by omega) _
  have ht:=S.tail hp 0 (Nat.zero_le _) V hv sep (fun z _ i j ij hi=>nil_le _ S.xnil (by omega) _)
  exact ht.trans (by simp)

end
end Fro95
