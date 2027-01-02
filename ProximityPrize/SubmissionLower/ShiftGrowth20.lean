import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
/-! Growth of a finite-dimensional space under a single multiplication. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1000000
noncomputable section
namespace ahk.Shift
open Module Submodule LinearMap
variable{K R E:Type*} [Field K][CommRing R][Algebra K R][CommRing E][Algebra K E]
 {V W:Submodule K R}{z:R}
theorem dUF(f:R →ₗ[K] E)(V:Submodule K R)[Module.Finite K V]:
  finrank K (V.map f)+finrank K (V⊓LinearMap.ker f:Submodule K R)=finrank K V:=by
 have h:=(f.domRestrict V).finrank_range_add_finrank_ker
 rw[range_domRestrict,ker_domRestrict] at h
 have e:=(Submodule.equivMapOfInjective V.subtype V.subtype_injective
  ((LinearMap.ker f).comap V.subtype)).finrank_eq
 rw[map_comap_subtype] at e
 exact(congrArg (finrank K (V.map f) + ·) e.symm).trans h
theorem t69{ι:Type*} [Fintype ι](v:ι→R):
  finrank K (span K (Set.range v))≤Fintype.card ι:=by
 classical
 exact(finrank_span_le_card _).trans ((Set.toFinset_card _).le.trans (Fintype.card_range_le v))
theorem t72{ι:Type*} [Fintype ι]{v:ι→R} [Module.Finite K V]
  (h:LinearIndependent K v)(hv:∀i,v i∈V):Fintype.card ι≤finrank K V:=by
 rw[←finrank_span_eq_card h]
 exact Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr hv))
def expand(z:R)(V:Submodule K R):Submodule K R:=
 V⊔V.map (LinearMap.mulLeft K z)
instance finite_expand (z:R) (V:Submodule K R) [Module.Finite K V]:
  Module.Finite K (expand z V):=by unfold expand;infer_instance
theorem t73(z:R)(V:Submodule K R):V≤expand z V:=le_sup_left
theorem t77(hv:z∈V)(x:R):x*z∈expand x V:=
 Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨z,hv,rfl⟩)
private def orbit(z:R)(V:Submodule K R):ℕ→ Submodule K R
 | 0=>V
 | n+1=>V⊔(orbit z V n).map (LinearMap.mulLeft K z)
private instance finite_orbit (z:R)(V:Submodule K R)[Module.Finite K V](n:ℕ):
  Module.Finite K (orbit z V n):=by
 induction n with
 | zero=>rw[orbit];infer_instance
 | succ n ih=>rw[orbit];infer_instance
private theorem t74(z:R)(V:Submodule K R)(n:ℕ):V≤orbit z V n:=by
 cases n with
 | zero=>exact le_refl _
 | succ n=>rw[orbit];exact le_sup_left
private theorem t76{x:R}(h:x∈V){i n:ℕ}(hi:i≤n)(z:R):
  z^i*x∈orbit z V n:=by
 induction i generalizing n with
 | zero=>simpa using t74 z V n h
 | succ i ih=>
  cases n with
  | zero=>omega
  | succ n=>
   rw[orbit,pow_succ',mul_assoc]
   exact Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨_,ih (by omega),rfl⟩)
private theorem t75(z:R)(V:Submodule K R)[Module.Finite K V](n:ℕ):
  finrank K (orbit z V n) ≤
   finrank K V+n*(finrank K (expand z V)-finrank K V):=by
 induction n with
 | zero=>rw[orbit,Nat.zero_mul,Nat.add_zero]
 | succ n ih=>
  let f:=LinearMap.mulLeft K z
  let W:=orbit z V n
  have h:V≤W:=t74 ..
  have h₀:=Submodule.finrank_sup_add_finrank_inf_eq V (V.map f)
  have h₁:=Submodule.finrank_sup_add_finrank_inf_eq V (W.map f)
  have h₂:=Submodule.finrank_mono (inf_le_inf (le_refl V) (Submodule.map_mono (f:=f) h))
  have h₃:=dUF f V
  have h₄:=dUF f W
  have h₅:=Submodule.finrank_mono (inf_le_inf h (le_refl (LinearMap.ker f)))
  rw[Nat.succ_mul]
  change finrank K (V⊔W.map f:Submodule K R) ≤
   finrank K V+(n*(finrank K (V⊔V.map f:Submodule K R)-finrank K V) +
   (finrank K (V⊔V.map f:Submodule K R)-finrank K V))
  change finrank K W≤finrank K V +
   n*(finrank K (V⊔V.map f:Submodule K R)-finrank K V) at ih
  omega
/-- The first increment is at least the number of independent polynomial strings. -/
theorem ai0[Module.Finite K V]{b:ℕ}(v:Fin b→R)
  (hv:∀i,v i∈V)
  (hi:∀n,LinearIndependent K (fun p:Fin b×Fin n=>z^p.2.val*v p.1)):
  finrank K V+b≤finrank K (expand z V):=by
 let n:=finrank K V
 have h:=t72 (V:=orbit z V n) (hi (n+1))
  (fun p=>t76 (hv p.1) (Nat.le_of_lt_succ p.2.isLt) z)
 simp only[Fintype.card_prod,Fintype.card_fin] at h
 have h₀:=h.trans (t75 z V n)
 have h₁:=Submodule.finrank_mono (t73 z V)
 by_contra! he
 have h₂:finrank K (expand z V)-finrank K V+1≤b:=by omega
 have h₃:=Nat.mul_le_mul_right (n+1) h₂
 have h₄:=h₃.trans h₀
 rw[Nat.mul_succ,Nat.add_mul,Nat.one_mul,mul_comm _ n] at h₄
 unfold n at h₄
 omega
/-- If the kernel accounts for the entire growth, the image has stabilized. -/
theorem aAn[Module.Finite K V](f:R →ₐ[K] E){b:ℕ}
  (hu:finrank K (expand z V)≤finrank K V+b)
  (hl:finrank K (V⊓LinearMap.ker f.toLinearMap:Submodule K R)+b ≤
   finrank K (expand z (V⊓LinearMap.ker f.toLinearMap))):
  ∀a∈V.map f.toLinearMap,f z*a∈V.map f.toLinearMap:=by
 let J:=LinearMap.ker f.toLinearMap
 have hs:expand z (V⊓J)≤expand z V⊓J:=by
  apply sup_le
  · exact inf_le_inf (t73 ..) le_rfl
  · rintro _ ⟨r,⟨hr,hj⟩,rfl⟩
    have h₀:f r=0:=hj
    exact⟨t77 hr _,show f (z*r)=0 by rw[map_mul,h₀,mul_zero]⟩
 have hg:=Submodule.finrank_mono hs
 have hr₀:=dUF f.toLinearMap V
 have hr₁:=dUF f.toLinearMap (expand z V)
 unfold J at hg
 have h₁:V.map f.toLinearMap=(expand z V).map f.toLinearMap:=
  Submodule.eq_of_le_of_finrank_le (Submodule.map_mono (t73 ..)) (by omega)
 rintro _ ⟨r,hr,rfl⟩
 rw[h₁]
 exact⟨z*r,t77 hr _,map_mul f z r⟩
end ahk.Shift
