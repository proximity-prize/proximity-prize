import ProximityPrize.SubmissionLower.HarvestFive18
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Harvest.CrossJet19
open Finset Polynomial
open scoped Classical
private def mon{A:Type} [CommRing A](x y z u v w:A)(a b c i j l:ℕ):=
 x^a*y^b*z^c*u^i*v^j*w^l
private theorem rules{A:Type} [CommRing A]{x y z u v w:A}
  (h₀:x-u=1)(h₁:x*u=v-y)(h₂:x*v=w-y*u-z)
  (h₃:y*u^2=u*w-z*u-v^2+y*v)(a b c i j l:ℕ):
  let M:=mon x y z u v w
  M a b c i j l=M (a+1) b c i j l-M a b c (i+1) j l ∧
  M (a+1) b c (i+1) j l=M a b c i (j+1) l-M a (b+1) c i j l ∧
  M (a+1) b c i (j+1) l=M a b c i j (l+1)-M a (b+1) c (i+1) j l-M a b (c+1) i j l ∧
  M a (b+1) c (i+2) j l=M a b c (i+1) j (l+1)-M a b (c+1) (i+1) j l -
   M a b c i (j+2) l+M a (b+1) c i (j+1) l:=by
 dsimp only[mon]
 simp only[pow_succ]
 refine⟨?_,?_,?_,?_⟩
 · linear_combination -(x^a*y^b*z^c*u^i*v^j*w^l)*h₀
 · linear_combination (x^a*y^b*z^c*u^i*v^j*w^l)*h₁
 · linear_combination (x^a*y^b*z^c*u^i*v^j*w^l)*h₂
 · linear_combination (x^a*y^b*z^c*u^i*v^j*w^l)*h₃
private def val(a b c i j l:ℕ):=Tag.val ⟨a,b,c,i,j,l⟩
private theorem liftRules(a b c i j l:ℕ):
  let M:=val
  M a b c i j l=M (a+1) b c i j l-M a b c (i+1) j l ∧
  M (a+1) b c (i+1) j l=M a b c i (j+1) l-M a (b+1) c i j l ∧
  M (a+1) b c i (j+1) l=M a b c i j (l+1)-M a (b+1) c (i+1) j l-M a b (c+1) i j l ∧
  M a (b+1) c (i+2) j l=M a b c (i+1) j (l+1)-M a b (c+1) (i+1) j l -
   M a b c i (j+2) l+M a (b+1) c i (j+1) l:=by
 exact rules (A:=S) (x:=Y₁) (y:=Y₂) (z:=Y₃) (u:=D₁) (v:=D₂) (w:=D₃) reduce₀ reduce₁ reduce₂ reduce₃ a b c i j l
variable{u k:ℕ}{M:Type} [AddCommGroup M]{F:S →+ M}
private theorem span(h:∀z:Tag,z.good u k→F z.val=0)(d:ℕ):
  ∀a b c i j l:ℕ,2*a+i=d→a+2*b+3*c+i+2*j+3*l=u→i+j+l≤k →
   F (val a b c i j l)=0:=by
 induction d using Nat.strong_induction_on with
 | ind d ih=>
  intro a b c i j l hd hw hr
  by_cases hn:(0<a→i=0∧j=0)∧(0<b→i≤1)
  · exact h ⟨a,b,c,i,j,l⟩ ⟨hw,hr,hn⟩
  by_cases ha:0<a
  · obtain⟨a,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by clear * - hd hw ha; omega:a≠0)
    cases i with
    | succ i=>
     rw[(liftRules a b c i j l).2.1,map_sub]
     rw[ih (2*a+i) (by omega) a b c i (j+1) l rfl (by omega) (by clear * - hr hd hw; omega),
      ih (2*a+i) (by omega) a (b+1) c i j l rfl (by omega) (by clear * - hr hd hw; omega),sub_zero]
    | zero=>
     obtain⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:j≠0)
     rw[(liftRules a b c 0 j l).2.2.1,map_sub,map_sub]
     rw[ih (2*a+0) (by omega) a b c 0 j (l+1) rfl (by clear * - hw; omega) (by omega),
      ih (2*a+1) (by omega) a (b+1) c 1 j l rfl (by clear * - hw; omega) (by omega),
      ih (2*a+0) (by omega) a b (c+1) 0 j l rfl (by clear * - hw; omega) (by omega),sub_zero,sub_zero]
  obtain⟨b,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by clear * - hd hw hn ha; omega:b≠0)
  obtain⟨i,rfl⟩:∃i',i=i'+2:=⟨i-2,by clear * - hd ha hw hn; omega⟩
  rw[(liftRules a b c i j l).2.2.2,map_add,map_sub,map_sub]
  rw[ih (2*a+(i+1)) (by omega) a b c (i+1) j (l+1) rfl (by omega) (by clear * - ha hd hr hw; omega),
   ih (2*a+(i+1)) (by omega) a b (c+1) (i+1) j l rfl (by omega) (by clear * - ha hd hr hw; omega),
   ih (2*a+i) (by omega) a b c i (j+2) l rfl (by omega) (by clear * - ha hd hr hw; omega),
   ih (2*a+i) (by omega) a (b+1) c i (j+1) l rfl (by omega) (by clear * - ha hd hr hw; omega),
   sub_zero,sub_zero,add_zero]
private theorem window(h:∀z:Tag,z.good u k→F z.val=0)(d:ℕ):
  ∀a b c i j l:ℕ,a+2*b+3*c+i+2*j+3*l+d=u→i+j+l+d≤k →
   F (val a b c i j l)=0:=by
 induction d with
 | zero=>
  intro a b c i j l hw hr
  exact span h _ a b c i j l rfl hw hr
 | succ d ih=>
  intro a b c i j l hw hr
  rw[(liftRules a b c i j l).1,map_sub,
   ih (a+1) b c i j l (by clear * - hw; omega) (by omega),
   ih a b c (i+1) j l (by clear * - hw; omega) (by omega),sub_zero]
theorem raw_ext{G:S →+ M}(h:∀z:Tag,z.good u k→F z.val=G z.val)
  (x:Tri)(hx:wt x≤u)(hk:u≤wt x+k):F (raw x)=G (raw x):=by
 have h₀:∀z:Tag,z.good u k→(F-G) z.val=0:=
  fun z hz=>sub_eq_zero.mpr (h z hz)
 have hw:=window h₀ (u-wt x) x.1 x.2.1 x.2.2 0 0 0
  (by unfold wt at *;omega) (by omega)
 simpa only[AddMonoidHom.sub_apply,val,Tag.val,pow_zero,mul_one,sub_eq_zero,raw] using hw
end Aster71.Contact.Harvest.CrossJet19
