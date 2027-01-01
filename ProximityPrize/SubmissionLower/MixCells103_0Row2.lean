import ProximityPrize.SubmissionLower.TiltCost7113
import ProximityPrize.SubmissionLower.JointValuesD
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
section PartP16MixBase
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Mix
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:Form k}{α β:k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
abbrev Stream(k:Type) [Field k]:=Form k→Form k
def peak(α:k):Stream k:=fun y=>xx 3+lineX α*y
def atom(α:k)(i h a b c d:ℕ):Stream k:=
 fun y=>peak α y^i*(unitJet α).raw h a b c d
theorem atom_mul(α:k)(i h a b c d j r e f g l:ℕ):
  atom α i h a b c d*atom α j r e f g l =
   atom α (i+j) (h+r) (a+e) (b+f) (c+g) (d+l):=by
 ext1 y
 rw[Pi.mul_apply,atom,atom,atom,pow_add,mul_mul_mul_comm,Jet.raw_mul]
inductive Pack(α:k) (q g w l p r n:ℕ):Stream k→ Prop where
 | base (i h a b c d:ℕ) (hq:i+a+b+c+d≤q) (hg:i+b+c+d≤g)
   (hw:4*i+b+2*c+3*d≤w)(hl:i+d≤l)(hp:i+c+d≤p)
   (hr:2*i+c+2*d≤r)(hn:i<n):
   Pack α q g w l p r n (atom α i h a b c d)
 | zero:Pack α q g w l p r n 0
 | add {x y:Stream k}:Pack α q g w l p r n x→ Pack α q g w l p r n y→ Pack α q g w l p r n (x+y)
 | sub {x y:Stream k}:Pack α q g w l p r n x→ Pack α q g w l p r n y→ Pack α q g w l p r n (x-y)
variable{q' g g' w' l' p' r' n':ℕ}{x y:Stream k}
theorem Pack.mono(hx:Pack α q g w l p r n x)
  (hq:q≤q')(hg:g≤g')(hw:w≤w')(hl:l≤l')(hp:p≤p')
  (hr:r≤r')(hn:n≤n'):Pack α q' g' w' l' p' r' n' x:=by
 induction hx with
 | base=>exact .base _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 | zero=>exact .zero
 | add _ _ h₁ h₂=>exact .add h₁ h₂
 | sub _ _ h₁ h₂=>exact .sub h₁ h₂
theorem Pack.mul(hx:Pack α q g w l p r n x)(hy:Pack α q' g' w' l' p' r' n' y):
  Pack α (q+q') (g+g') (w+w') (l+l') (p+p') (r+r') (n+n'-1) (x*y):=by
 induction hx with
 | zero=>rw[zero_mul];exact .zero
 | add _ _ h₁ h₂=>rw[add_mul];exact .add h₁ h₂
 | sub _ _ h₁ h₂=>rw[sub_mul];exact .sub h₁ h₂
 | base=>
  induction hy with
  | zero=>rw[mul_zero];exact .zero
  | add _ _ h₁ h₂=>rw[mul_add];exact .add h₁ h₂
  | sub _ _ h₁ h₂=>rw[mul_sub];exact .sub h₁ h₂
  | base=>
   rw[atom_mul]
   exact .base _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
def Lift(α:k)(i z:ℕ):Prop:=
 ∃x:Stream k,(∀y,lineX α^(5*i)∣x y) ∧
  Pack α (i+z) (i+z) (4*i) i (i+(z-2*i)) (2*i) i
   (atom α i (4*i-z) z 0 0 0-x)
theorem lift_0(α:k):Lift α 1 0:=by
 let v:Stream k:=0+atom α 0 0 1 0 0 0-atom α 0 1 0 1 0 0+atom α 0 2 0 0 1 0-atom α 0 3 0 0 0 1
 refine⟨atom α 1 (4-0) 0 0 0 0-v,?_,?_⟩
 · intro y
   refine⟨0+1*y^1,?_⟩
   simp only[v,Pi.sub_apply,Pi.add_apply,Pi.zero_apply,atom,peak,unitJet,Jet.raw,lead]
   ring
 rw[show 4*1-0=4-0 by decide,sub_sub_cancel]
 exact .sub (.add (.sub (.add (.zero) (.base 0 0 1 0 0 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 1 0 1 0 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 2 0 0 1 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 3 0 0 0 1 Dp Dp Dp Dp Dp Dp Dp)
theorem lift_1(α:k):Lift α 1 1:=by
 let v:Stream k:=0+atom α 0 0 1 1 0 0-atom α 0 1 0 2 0 0+atom α 0 2 0 1 1 0-atom α 0 3 0 1 0 1
 refine⟨atom α 1 (4-1) 1 0 0 0-v,?_,?_⟩
 · intro y
   refine⟨0+1*xx 1^1*xx 3^1+1*xx 0^1*y^1+1*lineX α^1*xx 2^1*xx 3^1+1*lineX α^1*xx 1^1*y^1+1*lineX α^2*xx 3^2+1*lineX α^2*xx 2^1*y^1+1*lineX α^3*xx 3^1*y^1,?_⟩
   simp only[v,Pi.sub_apply,Pi.add_apply,Pi.zero_apply,atom,peak,unitJet,Jet.raw,lead]
   ring
 rw[show 4*1-1=4-1 by decide,sub_sub_cancel]
 exact .sub (.add (.sub (.add (.zero) (.base 0 0 1 1 0 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 1 0 2 0 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 2 0 1 1 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 3 0 1 0 1 Dp Dp Dp Dp Dp Dp Dp)
theorem lift_2(α:k):Lift α 1 2:=by
 let v:Stream k:=0+atom α 0 0 1 2 0 0-atom α 0 1 0 3 0 0+atom α 0 2 0 2 1 0-atom α 0 2 1 1 0 1-atom α 0 2 1 1 0 1+atom α 0 1 2 0 0 1
 refine⟨atom α 1 (4-2) 2 0 0 0-v,?_,?_⟩
 · intro y
   refine⟨0-1*xx 1^2*xx 2^1+2*xx 0^1*xx 1^1*xx 3^1+1*xx 0^2*y^1-2*lineX α^1*xx 1^1*xx 2^2+1*lineX α^1*xx 1^2*xx 3^1+2*lineX α^1*xx 0^1*xx 2^1*xx 3^1+2*lineX α^1*xx 0^1*xx 1^1*y^1-1*lineX α^2*xx 2^3+1*lineX α^2*xx 1^2*y^1+2*lineX α^2*xx 0^1*xx 3^2+2*lineX α^2*xx 0^1*xx 2^1*y^1-1*lineX α^3*xx 2^2*xx 3^1+2*lineX α^3*xx 1^1*xx 3^2+2*lineX α^3*xx 1^1*xx 2^1*y^1+2*lineX α^3*xx 0^1*xx 3^1*y^1+1*lineX α^4*xx 2^1*xx 3^2+1*lineX α^4*xx 2^2*y^1+2*lineX α^4*xx 1^1*xx 3^1*y^1+1*lineX α^5*xx 3^3+2*lineX α^5*xx 2^1*xx 3^1*y^1+1*lineX α^6*xx 3^2*y^1,?_⟩
   simp only[v,Pi.sub_apply,Pi.add_apply,Pi.zero_apply,atom,peak,unitJet,Jet.raw,lead]
   ring
 rw[show 4*1-2=4-2 by decide,sub_sub_cancel]
 exact .add (.sub (.sub (.add (.sub (.add (.zero) (.base 0 0 1 2 0 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 1 0 3 0 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 2 0 2 1 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 2 1 1 0 1 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 2 1 1 0 1 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 1 2 0 0 1 Dp Dp Dp Dp Dp Dp Dp)
theorem lift_3(α:k):Lift α 1 3:=by
 let v:Stream k:=0+atom α 0 0 3 0 0 1-atom α 0 1 2 1 0 1-atom α 0 1 2 1 0 1-atom α 0 0 2 1 1 0-atom α 0 0 2 1 1 0+atom α 0 1 1 2 1 0+atom α 0 1 1 2 1 0+atom α 0 1 1 2 1 0-atom α 0 1 2 0 2 0+atom α 0 0 1 3 0 0-atom α 0 1 0 4 0 0
 refine⟨atom α 1 (4-3) 3 0 0 0-v,?_,?_⟩
 · intro y
   refine⟨0+1*xx 1^4-3*xx 0^1*xx 1^2*xx 2^1+1*xx 0^2*xx 2^2+2*xx 0^2*xx 1^1*xx 3^1+1*xx 0^3*y^1+1*lineX α^1*xx 1^3*xx 2^1-4*lineX α^1*xx 0^1*xx 1^1*xx 2^2+1*lineX α^1*xx 0^1*xx 1^2*xx 3^1+4*lineX α^1*xx 0^2*xx 2^1*xx 3^1+3*lineX α^1*xx 0^2*xx 1^1*y^1-2*lineX α^2*xx 1^2*xx 2^2+3*lineX α^2*xx 1^3*xx 3^1-1*lineX α^2*xx 0^1*xx 2^3+3*lineX α^2*xx 0^1*xx 1^2*y^1+3*lineX α^2*xx 0^2*xx 3^2+3*lineX α^2*xx 0^2*xx 2^1*y^1-3*lineX α^3*xx 1^1*xx 2^3+2*lineX α^3*xx 1^2*xx 2^1*xx 3^1+1*lineX α^3*xx 1^3*y^1+1*lineX α^3*xx 0^1*xx 2^2*xx 3^1+4*lineX α^3*xx 0^1*xx 1^1*xx 3^2+6*lineX α^3*xx 0^1*xx 1^1*xx 2^1*y^1+3*lineX α^3*xx 0^2*xx 3^1*y^1-1*lineX α^4*xx 2^4-3*lineX α^4*xx 1^1*xx 2^2*xx 3^1+4*lineX α^4*xx 1^2*xx 3^2+3*lineX α^4*xx 1^2*xx 2^1*y^1+5*lineX α^4*xx 0^1*xx 2^1*xx 3^2+3*lineX α^4*xx 0^1*xx 2^2*y^1+6*lineX α^4*xx 0^1*xx 1^1*xx 3^1*y^1-2*lineX α^5*xx 2^3*xx 3^1+3*lineX α^5*xx 1^1*xx 2^1*xx 3^2+3*lineX α^5*xx 1^1*xx 2^2*y^1+3*lineX α^5*xx 1^2*xx 3^1*y^1+3*lineX α^5*xx 0^1*xx 3^3+6*lineX α^5*xx 0^1*xx 2^1*xx 3^1*y^1+1*lineX α^6*xx 2^3*y^1+3*lineX α^6*xx 1^1*xx 3^3+6*lineX α^6*xx 1^1*xx 2^1*xx 3^1*y^1+3*lineX α^6*xx 0^1*xx 3^2*y^1+2*lineX α^7*xx 2^1*xx 3^3+3*lineX α^7*xx 2^2*xx 3^1*y^1+3*lineX α^7*xx 1^1*xx 3^2*y^1+1*lineX α^8*xx 3^4+3*lineX α^8*xx 2^1*xx 3^2*y^1+1*lineX α^9*xx 3^3*y^1,?_⟩
   simp only[v,Pi.sub_apply,Pi.add_apply,Pi.zero_apply,atom,peak,unitJet,Jet.raw,lead]
   ring
 rw[show 4*1-3=4-3 by decide,sub_sub_cancel]
 exact .sub (.add (.sub (.add (.add (.add (.sub (.sub (.sub (.sub (.add (.zero) (.base 0 0 3 0 0 1 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 1 2 1 0 1 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 1 2 1 0 1 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 0 2 1 1 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 0 2 1 1 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 1 1 2 1 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 1 1 2 1 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 1 1 2 1 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 1 2 0 2 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 0 1 3 0 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 1 0 4 0 0 Dp Dp Dp Dp Dp Dp Dp)
end Aster71.Contact.Mix
end
end PartP16MixBase
end
section
section PartP16MixPower
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Mix
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:Form k}{α β:k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
theorem Lift.join{u v:ℕ}(h:Lift α i z)(h':Lift α u v)(hz:z≤3*i)
  (hv:v≤3*u)(ha:z-2*i+(v-2*u)≤z+v-2*(i+u)):
  Lift α (i+u) (z+v):=by
 obtain⟨x,hx,he⟩:=h
 obtain⟨y,hy,hf⟩:=h'
 refine⟨x*y,?_,?_⟩
 · intro j
   rw[Pi.mul_apply,mul_add,pow_add]
   exact mul_dvd_mul (hx j) (hy j)
 have t:Pack α (i+z) (i+z) (4*i) i (i+(z-2*i)) (2*i) (i+1) x:=by
  have h₀:Pack α (i+z) (i+z) (4*i) i (i+(z-2*i)) (2*i) (i+1) (atom α i (4*i-z) z 0 0 0):=
   .base _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  simpa only[sub_sub_cancel] using h₀.sub (he.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl (by omega))
 have s:Pack α (u+v) (u+v) (4*u) u (u+(v-2*u)) (2*u) (u+1) (atom α u (4*u-v) v 0 0 0):=
  .base _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 have ha:=(he.mul s).add ((t.mul hf).mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl (by omega))
 rw[sub_mul,mul_sub,sub_add_sub_cancel,atom_mul,show 4*i-z+(4*u-v)=4*(i+u)-(z+v) by omega] at ha
 exact ha.mono (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
theorem lift_all(α:k)(hz:z≤3*i):Lift α i z:=by
 induction i generalizing z with
 | zero=>
  rw[show z=0 by omega]
  refine⟨atom α 0 0 0 0 0 0,fun _=>by simp,?_⟩
  rw[show 4*0-0=0 by decide,sub_self]
  exact .zero
 | succ i ih=>
  let j:=if 2*(i+1)<z then 3 else min 2 z
  have step (t:ℕ) (ht:t≤3):Lift α 1 t:=by
   interval_cases t
   · exact lift_0 _
   · exact lift_1 _
   · exact lift_2 _
   · exact lift_3 _
  have hj:=step j (by unfold j;split<;>omega)
  have ht:z-j≤3*i∧j≤3*1∧z-j-2*i+(j-2*1)≤z-j+j-2*(i+1)∧z-j+j=z:=by
   unfold j;split<;>omega
  have hh:=(ih ht.1).join hj ht.1 ht.2.1 ht.2.2.1
  rwa[ht.2.2.2] at hh
end Aster71.Contact.Mix
end
end PartP16MixPower
end
section
section PartP16MixTicket
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Mix
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:Form k}{α β:k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Tickets.Fourth
variable{S:Submodule k (Stream k)}{o:ℕ}
def block(q:ℕ)(F:Form k):Stream k:=fun _=>homogeneousComponent q F
theorem block_add(F G:Form k):block q (F+G)=block q F+block q G:=by
 ext1;simp only[block,map_add,Pi.add_apply]
theorem block_sub(F G:Form k):block q (F-G)=block q F-block q G:=by
 ext1;simp only[block,map_sub,Pi.sub_apply]
theorem block_zero:block q (0:Form k)=0:=by
 ext1;simp[block]
theorem block_raw(α:k)(h a b c d:ℕ)(he:a+b+c+d=q):
  block q ((unitJet α).raw h a b c d)=atom α 0 h a b c d:=by
 ext1
 simp only[block,homogeneousComponent_of_mem (raw_hom ..),atom,pow_zero,one_mul]
 split<;>first | rfl | omega
theorem filter_pack(ht:(unitJet α).FourthNarrow s w t l p r F):
  Pack α q q w l p r 1 (block q F):=by
 induction ht with
 | zero=>rw[block_zero];exact .zero
 | add _ _ u v=>rw[block_add];exact u.add v
 | sub _ _ u v=>rw[block_sub];exact u.sub v
 | base h a b c d h₁ h₂ h₃ h₄ h₅ h₆=>
  by_cases he:a+b+c+d=q
  · rw[block_raw _ _ _ _ _ _ he]
    exact .base _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
  have hz:block q ((unitJet α).raw h a b c d)=0:=by
   ext1
   simp only[block,homogeneousComponent_of_mem (raw_hom ..),Pi.zero_apply]
   split<;>first | rfl | omega
  rw[hz];exact .zero
theorem filter_mem(ht:(unitJet α).FourthNarrow s w t l p r F)
  (hs:∀h' a b c d,a+b+c+d=q→s≤b+2*c+3*d→ b+2*c+3*d≤w →
   (s=b+2*c+3*d→t≤c+2*d)→d≤l→c+d≤p→c+2*d≤r →
   atom α i (h+h') (o+a) b c d∈S):
  atom α i h o 0 0 0*block q F∈S:=by
 induction ht with
 | zero=>rw[block_zero,mul_zero];exact S.zero_mem
 | add _ _ u v=>rw[block_add,mul_add];exact S.add_mem u v
 | sub _ _ u v=>rw[block_sub,mul_sub];exact S.sub_mem u v
 | base h' a b c d h₁ h₂ h₃ h₄ h₅ h₆=>
  by_cases he:a+b+c+d=q
  · rw[block_raw _ _ _ _ _ _ he,atom_mul,Nat.add_zero,zero_add,zero_add,zero_add]
    exact hs _ _ _ _ _ he h₁ h₂ h₃ h₄ h₅ h₆
  have hz:block q ((unitJet α).raw h' a b c d)=0:=by
   ext1
   simp only[block,homogeneousComponent_of_mem (raw_hom ..),Pi.zero_apply]
   split<;>first | rfl | omega
  rw[hz,mul_zero];exact S.zero_mem
theorem filter_dvd(hf:lineX α^m∣F)(y:Form k):lineX α^m∣block q F y:=by
 rw[block,lineX,←map_pow,C_dvd_iff_dvd_coeff]
 rw[lineX,←map_pow,C_dvd_iff_dvd_coeff] at hf
 intro x
 rw[coeff_homogeneousComponent]
 split
 · exact hf x
 exact dvd_zero _
theorem buy(α:k)(hw:b+2*c+3*d≤w)(hd:d≤l)(hc:c+d≤p)(hr:c+2*d≤r)
  (hg:u=capGain a b c (w-(b+2*c+3*d)) (l-d) (p-(c+d)) (r-(c+2*d)))(h:ℕ):
  ∃G,lineX α^(a+u+h)∣G ∧
   (unitJet α).FourthNarrow (b+2*c+3*d) w (c+2*d+1) l p r (G-(unitJet α).raw h a b c d):=by
 obtain⟨v,hv,he⟩:=allocate (contact α) hg
 have ht:(unitJet α).FourthNarrow (3*d) (3*d) (2*d) d d (2*d) ((unitJet α).raw h 0 0 0 d):=
  .base _ _ _ _ _ (by omega) (by omega) (by omega) le_rfl (by omega) (by omega)
 have hm:=he.mul ht
 simp only[sub_mul,Jet.raw_mul,zero_add,Nat.add_zero] at hm
 refine⟨v*(unitJet α).raw h 0 0 0 d,?_,hm.expand (by omega) (by omega) (by omega) (by omega) (by omega)⟩
 rw[pow_add,Jet.raw]
 exact mul_dvd_mul hv (show(unitJet α).t^h∣ _ by simp)
end Aster71.Contact.Mix
end
end PartP16MixTicket
end
section
section PartP16MixTrade
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Mix
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:Form k}{α β:k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Tickets.Fourth
variable{S:Submodule k (Stream k)}{o g:ℕ}
theorem spend(hi:g≤ i)(hz:z≤3*g)
  (ht:m≤5*g+o+u)(hf:lineX α^u∣F)
  (hp:Pack α q q w l p r 1 (block q F))
  (kill:∀x:Stream k,(∀y,lineX α^m∣x y)→x∈S)
  (low:∀x,Pack α (i+z+o+q) (i+z+q) (4*i+w) (i+l) (i+(z-2*g)+p) (2*i+r) i x→x∈S):
  atom α i (4*g-z) (z+o) 0 0 0*block q F∈S:=by
 obtain⟨x,hx,he⟩:=lift_all α hz
 have ha:Pack α (i-g+o) (i-g) (4*(i-g)) (i-g) (i-g) (2*(i-g)) (i-g+1)
   (atom α (i-g) 0 o 0 0 0):=
  .base _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 have hc:=low _ (((he.mul ha).mul hp).mono (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
 have hd:x*atom α (i-g) 0 o 0 0 0*block q F∈S:=by
  apply kill
  intro y
  refine(pow_dvd_pow _ ht).trans ?_
  rw[Pi.mul_apply,Pi.mul_apply,pow_add,pow_add]
  refine mul_dvd_mul (mul_dvd_mul (hx y) ?_) (filter_dvd hf y)
  rw[atom,Jet.raw]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
   (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (contact α).first _) _) _) _) _) _
 rw[sub_mul,sub_mul,atom_mul,Nat.add_sub_of_le hi,Nat.add_zero] at hc
 simpa only[sub_add_cancel] using S.add_mem hc hd
theorem trade(hi:g≤ i)(hz:z≤3*g)
  (hw:b+2*c+3*d≤w)(hd:d≤l)(hc:c+d≤p)(hr:c+2*d≤r)
  (hg:u=capGain a b c (w-(b+2*c+3*d)) (l-d) (p-(c+d)) (r-(c+2*d)))
  (ht:m≤5*g+o+(a+u+h))
  (kill:∀x:Stream k,(∀y,lineX α^m∣x y)→x∈S)
  (low:∀x,Pack α (i+z+o+(a+b+c+d)) (i+z+(a+b+c+d)) (4*i+w) (i+l) (i+(z-2*g)+p) (2*i+r) i x→x∈S)
  (late:∀h' a' b' c' d',a'+b'+c'+d'=a+b+c+d→ b+2*c+3*d≤b'+2*c'+3*d' →
   b'+2*c'+3*d'≤w→(b+2*c+3*d=b'+2*c'+3*d'→c+2*d<c'+2*d') →
   d'≤l→c'+d'≤p→c'+2*d'≤r →
   atom α i (4*g-z+h') (z+o+a') b' c' d'∈S):
  atom α i (4*g-z+h) (z+o+a) b c d∈S:=by
 obtain⟨F,hF,hn⟩:=buy α hw hd hc hr hg h
 have hg₀:(unitJet α).FourthNarrow (b+2*c+3*d) w (c+2*d) l p r ((unitJet α).raw h a b c d):=
  .base _ _ _ _ _ le_rfl hw (by omega) hd hc hr
 have hm:=(hn.expand le_rfl (Nat.le_succ _) le_rfl le_rfl le_rfl).add hg₀
 rw[sub_add_cancel] at hm
 have he:=spend hi hz ht hF (filter_pack (q:=a+b+c+d) hm) kill low
 have hL:=filter_mem (i:=i) (h:=4*g-z) (o:=z+o) (S:=S) (q:=a+b+c+d) hn late
 rw[block_sub,block_raw _ _ _ _ _ _ rfl,mul_sub,atom_mul,Nat.add_zero,zero_add,zero_add,zero_add] at hL
 simpa only[sub_sub_cancel] using S.sub_mem he hL
end Aster71.Contact.Mix
end
end PartP16MixTrade
end
section
section PartP16MixCut
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Mix
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:Form k}{α β:k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Tickets.Fourth
variable{B g x y:ℕ}
structure Line where
 b:ℕ
 c:ℕ
 s:ℕ
 e:ℕ
 f:ℕ
 r:ℕ
namespace Line
def gain(L:Line)(x y:ℕ):=
 capGain x L.b L.c L.s L.e (L.f-y) L.r
theorem mono(L:Line)(h:x≤y)(hu:v≤u):L.gain x u≤L.gain y v:=by
 unfold gain capGain Tickets.pairedGain Tickets.gain Tickets.limit
 dsimp only
 gcongr
theorem triple(L:Line):L.gain x y≤3*x:=by
 exact(min_le_left ..).trans ((min_le_left ..).trans ((min_le_left ..).trans (min_le_left ..)))
def room(B x:ℕ):=min x (B-x)
def Ready(L:Line)(m B x g:ℕ):Prop:=
 ∃z,z≤3*g∧z≤room B x∧z-2*g≤L.f ∧
  4*g-z+g≤ m-(x+L.gain (room B x) 0) ∧
  L.gain (room B x) 0≤L.gain (room B x-z) (z-2*g)
def test(L:Line)(B u t g z:ℕ):Bool:=
 decide (t+2*z≤B∧z-2*g≤L.f∧u≤L.gain (min t (B-(t+2*z))) (z-2*g))
def trim(L:Line)(B u t g:ℕ):ℕ→ℕ
 | 0=>0
 | j+1=>if L.test B u t g (j+1) then j+1 else L.trim B u t g j
theorem trimmed(L:Line)(B u t g n:ℕ):
  L.trim B u t g n≤n∧(L.trim B u t g n=0∨L.test B u t g (L.trim B u t g n)):=by
 induction n with
 | zero=>exact⟨le_rfl,Or.inl rfl⟩
 | succ n ih=>
  rw[trim]
  split
  · exact⟨le_rfl,Or.inr ‹_›⟩
  exact⟨Nat.le_succ_of_le ih.1,ih.2⟩
def front(L:Line)(m B g:ℕ):=
 let u:=L.gain m 0
 if 5*g+u≤ m then
  let t:=m-(5*g+u)
  t+1+L.trim B u t g (3*g)
 else 0
def back(m B g:ℕ):=(3*B+5*g+1-m)/2
theorem from_front(L:Line)(hx:x<L.front m B g):L.Ready m B x g:=by
 let u:=L.gain m 0
 let t:=m-(5*g+u)
 have he:5*g+u≤ m∧x<t+1+L.trim B u t g (3*g):=by
  unfold front at hx
  dsimp only at hx
  split at hx
  · exact⟨‹_›,hx⟩
  omega
 have ht:t+5*g+u=m:=by unfold t;omega
 have h₀:=L.trimmed B u t g (3*g)
 have hm:L.gain (room B x) 0≤u:=L.mono (show room B x≤ m by unfold room;omega) le_rfl
 by_cases hv:x≤t
 · exact⟨0,by omega,by omega,by omega,by omega,by simp⟩
 let z:=L.trim B u t g (3*g)
 have hz:z≤3*g:=h₀.1
 have h₁:L.test B u t g z:=h₀.2.resolve_left (by omega)
 rw[test,decide_eq_true_eq] at h₁
 refine⟨x-t,by omega,by unfold room;omega,by omega,by omega,hm.trans (h₁.2.2.trans ?_)⟩
 apply L.mono
 · unfold room;omega
 omega
theorem from_back(L:Line)(hx:back m B g≤x)(hb:x≤B):L.Ready m B x g:=by
 have hh:L.gain (room B x) 0≤3*(B-x):=L.triple.trans (by unfold room;omega)
 unfold back at hx
 exact⟨0,by omega,by omega,by omega,by omega,by simp⟩
end Line
end Aster71.Contact.Mix
end
end PartP16MixCut
end
section
section PartP16MixFee
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Mix
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:Form k}{α β:k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{B g x y:ℕ}
namespace Line
def tick(L:Line)(m B x g:ℕ):=
 if x<L.front m B g∨back m B g≤x then 1 else 0
def saving(L:Line)(m B x i:ℕ):= ∑j∈range i,L.tick m B x (j+1)
def price(L:Line)(m B x i:ℕ):=
 m-(x+L.gain (room B x) 0)-L.saving m B x i
theorem choose(L:Line)(m i:ℕ)(hb:x≤B):
  ∃g,L.saving m B x i≤g∧g≤ i∧L.Ready m B x g:=by
 induction i with
 | zero=>
  exact⟨0,by simp[saving],le_rfl,0,le_rfl,by omega,by omega,by omega,by simp⟩
 | succ i ih=>
  obtain⟨g,hg,hi,hr⟩:=ih
  rw[saving,sum_range_succ,tick]
  unfold saving at hg
  split
  · rename_i h
    exact⟨i+1,by omega,le_rfl,h.elim L.from_front (fun hx=>L.from_back hx hb)⟩
  exact⟨g,by omega,by omega,hr⟩
theorem price_eq(L:Line)(m i:ℕ)(hb:x≤B):
  L.price m B x i+L.saving m B x i=m-(x+L.gain (room B x) 0):=by
 obtain⟨g,hg,_,z,_,_,_,hz,_⟩:=L.choose m i hb
 unfold price
 omega
def bonus(L:Line)(m B n i:ℕ):=
 loop (fun j=>min n (L.front m B (j+1))+(n-max (L.front m B (j+1)) (back m B (j+1)))) i
theorem bonus_eq(L:Line)(m B n i:ℕ):
  L.bonus m B n i= ∑x∈range n,L.saving m B x i:=by
 rw[bonus,loop_eq]
 simp only[saving]
 rw[sum_comm (s:=range n)]
 refine sum_congr rfl fun j _=> ?_
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,tick,←ih]
  split<;>omega
end Line
variable{D W H P R K N:ℕ}
def lane(w l p r b c d:ℕ):Line:=
 ⟨b,c,w-(b+2*c+3*d),l-d,p-(c+d),r-(c+2*d)⟩
def due(i m w l p r K a b c d:ℕ):=
 (lane w l p r b c d).price m (K-2*(b+c+d)) a i
theorem exchange{S:Submodule k (Stream k)}
  (hw:b+2*c+3*d≤w)(hd:d≤l)(hc:c+d≤p)(hr:c+2*d≤r)
  (ht:a+b+c+d+(b+c+d)≤K)(hh:due i m w l p r K a b c d≤h)
  (kill:∀x:Stream k,(∀y,lineX α^m∣x y)→x∈S)
  (low:∀x,Pack α (i+a+b+c+d) (i+K-(a+b+c+d)) (4*i+w) (i+l) (i+p) (2*i+r) i x→x∈S)
  (late:∀h' a' b' c' d',a'+b'+c'+d'=a+b+c+d→ b+2*c+3*d≤b'+2*c'+3*d' →
   b'+2*c'+3*d'≤w→(b+2*c+3*d=b'+2*c'+3*d'→c+2*d<c'+2*d') →
   d'≤l→c'+d'≤p→c'+2*d'≤r→a'+b'+c'+d'+(b'+c'+d')≤K →
   atom α i h' a' b' c' d'∈S):
  atom α i h a b c d∈S:=by
 let L:=lane w l p r b c d
 let B:=K-2*(b+c+d)
 let A:=Line.room B a
 let o:=a-A
 obtain⟨g,hg,hi,z,hz,hA,hp,hx,he⟩:=L.choose m i (show a≤B by unfold B;omega)
 change z≤A at hA
 change z-2*g≤p-(c+d) at hp
 change m-(a+L.gain A 0)-L.saving m B a i≤h at hh
 change 4*g-z+g≤ m-(a+L.gain A 0) at hx
 change L.gain A 0≤L.gain (A-z) (z-2*g) at he
 have ha:A≤a∧A+2*(b+c+d)+a≤K:=by unfold A Line.room B;omega
 have h₀:z+o+(A-z)=a:=by unfold o;omega
 have h₁:4*g-z+(h-(4*g-z))=h:=by omega
 have hu:L.gain (A-z) (z-2*g)=Tickets.Fourth.capGain (A-z) b c (w-(b+2*c+3*d)) (l-d)
   (p-(z-2*g)-(c+d)) (r-(c+2*d)):=by
  unfold L lane Line.gain
  dsimp only
  rw[show p-(c+d)-(z-2*g)=p-(z-2*g)-(c+d) by omega]
 rw[←h₁,←h₀]
 refine trade hi hz hw hd (by omega) hr hu (by omega) kill (fun x hx=>low x ?_) ?_
 · exact hx.mono (by omega) (by omega) le_rfl le_rfl (by omega) le_rfl le_rfl
 intro h' a' b' c' d' ht' hw' hw'' he' hd' hc' hr'
 exact late _ _ _ _ _ (by omega) hw' hw'' he' hd' (by omega) hr' (by omega)
end Aster71.Contact.Mix
end
end PartP16MixFee
end
section
namespace Aster71.Contact.JointSeed
def reduceR(e f t:ℕ):=min (min e f) (min (f+min e f) t/2)
def reduceF(e f t:ℕ):=min (f+min e f) t-reduceR e f t
def reduceU(b c s e f t:ℕ):=
 let r:=min e f
 min (min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))) (min (s+t) (s+(b+t)/2))
theorem reduceRF(e f t:ℕ):reduceR e f t≤reduceF e f t:=by
 unfold reduceF reduceR
 omega
theorem capEq(i b c s e f p:ℕ):
  Tickets.Fourth.capGain i b c s e f p =
  let t:=min (2*p) (p+min e c)
  let r:=reduceR e f t
  let j:=reduceF e f t
  let u:=reduceU b c s e f t
  min (min (3*i) (2*i+r)) (min (i+j+r) u):=by
 have mid (x y r:ℕ):
   min (min (3*i) (2*i+r)) (min (i+x+r) (i+y)) =
    min (min (3*i) (2*i+min r (min (x+r) y/2)))
     (i+(min (x+r) y-min r (min (x+r) y/2))+min r (min (x+r) y/2)):=by
  have:=min_le_right r (min (x+r) y/2)
  omega
 dsimp only[Tickets.Fourth.capGain,Tickets.pairedGain,Tickets.gain,reduceF,reduceR,reduceU]
 generalize Tickets.limit b c s (min e f)=v
 generalize min (2*p) (p+min e c)=t
 generalize min e f=r
 have ht:=mid f t r
 rw[←min_assoc (min (3*i) _) (i+_+_) _ , ←ht]
 simp only[min_assoc,min_left_comm,min_comm]
end Aster71.Contact.JointSeed
section PartP16MixSum
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Mix
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:Form k}{α β:k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{B:ℕ}
namespace Line
open JointSeed
def t₀(L:Line):=min (2*L.r) (L.r+min L.e L.c)
def small(L:Line):=reduceR L.e L.f L.t₀
def middle(L:Line):=reduceF L.e L.f L.t₀
def last(L:Line):=reduceU L.b L.c L.s L.e L.f L.t₀
def left(L:Line)(m n:ℕ):=clippedRamp m n L.small L.middle L.last
def right(L:Line)(m B n:ℕ):=reverseRamp m B n L.small L.middle L.last
theorem gain_eq(L:Line)(x:ℕ):
  L.gain x 0=min (min (3*x) (2*x+L.small)) (min (x+L.middle+L.small) L.last):=by
 unfold gain
 rw[Nat.sub_zero]
 exact capEq ..
theorem left_eq(L:Line)(m n:ℕ):
  L.left m n= ∑x∈range n,(m-(x+L.gain x 0)):=by
 rw[left,clipped_eq _ _ _ _ _ (show L.small≤L.middle from reduceRF ..)]
 simp only[gain_eq]
theorem right_eq(L:Line)(m B n:ℕ):
  L.right m B n= ∑x∈range n,(m+x-(B+L.gain x 0)):=by
 rw[right,reverse_eq _ _ _ _ _ _ (show L.small≤L.middle from reduceRF ..)]
 simp only[gain_eq]
def sum(L:Line)(m B n i:ℕ):=
 let t:=min n (B/2+1)
 let u:=B+1-t
 L.left m t+(L.right m B u-L.right m B (u-(n-t)))-L.bonus m B n i
theorem sum_eq(L:Line)(m i:ℕ)(hn:n≤B+1):
  L.sum m B n i= ∑x∈range n,L.price m B x i:=by
 let t:=min n (B/2+1)
 let u:=B+1-t
 have ht:t≤n:=min_le_left ..
 have hu:n-t≤u:=by unfold u;omega
 change L.left m t+(L.right m B u-L.right m B (u-(n-t)))-L.bonus m B n i=_
 rw[left_eq,right_eq,right_eq,endSum _ hu,bonus_eq]
 suffices (∑x∈range t,(m-(x+L.gain x 0))) +
   (∑x∈range (n-t),(m+(u-1-x)-(B+L.gain (u-1-x) 0))) =
   ∑x∈range n,(m-(x+L.gain (room B x) 0)) by
  rw[this]
  have he (x:ℕ) (hx:x∈range n):=(L.price_eq m i (show x≤B by rw[mem_range] at hx;omega)).symm
  rw[sum_congr rfl he,sum_add_distrib,Nat.add_sub_cancel]
 conv_rhs=>rw[←Nat.add_sub_of_le ht,sum_range_add]
 refine congrArg₂ Nat.add ?_ ?_
 · refine sum_congr rfl fun x hx=> ?_
   have he:room B x=x:=by rw[mem_range] at hx;unfold room;unfold t at hx;omega
   rw[he]
 refine sum_congr rfl fun x hx=> ?_
 rw[mem_range] at hx
 have h₁:room B (t+x)=u-1-x:=by unfold room;unfold u t at *;omega
 rw[h₁]
 unfold u
 omega
end Line
end Aster71.Contact.Mix
end
end PartP16MixSum
end
section
section PartP16MixSpan
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 18000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Mix
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:Form k}{α β:k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
structure Quota where
 D:ℕ
 W:ℕ
 H:ℕ
 P:ℕ
 K:ℕ
 R:ℕ
 N:ℕ
 M:ℕ
namespace Quota
abbrev naW4:=ℕ×ℕ
def supports(T:Quota):List naW4:=
 if T.W=103 then [(46,49),(43,53),(39,58)] else [(T.P,T.R)]
def choices(T:Quota)(i c d:ℕ):=
 T.supports.filter fun z=>decide (i+c+d≤z.1∧2*i+c+2*d≤z.2)
theorem choices_ok{T:Quota}{q:naW4}:
  q∈T.choices i c d↔q∈T.supports∧i+c+d≤q.1∧2*i+c+2*d≤q.2:=by
 simp only[choices,List.mem_filter,decide_eq_true_eq]
def bestRow(v:naW4→ℕ):List naW4→naW4
 | []=>(0,0)
 | z :: zs=>
  let y:=bestRow v zs
  if zs=[]∨v z≤v y then z else y
theorem bestRow_mem(v:naW4→ℕ)(zs:List naW4)(hn:zs≠[]):
  bestRow v zs∈zs:=by
 induction zs with
 | nil=>exact(hn rfl).elim
 | cons z zs ih=>
  rw[bestRow]
  split
  · exact List.mem_cons_self
  · rename_i h
    exact List.mem_cons_of_mem _ (ih (fun he=>h (Or.inl he)))
def count(T:Quota)(i b c d:ℕ):=
 min (T.D+1-(i+b+c+d)) (T.K+1-2*(i+b+c+d))
def slab(T:Quota)(i b c d:ℕ)(q:naW4):Line:=
 lane (T.W-4*i) (min T.H (q.2/2)-i) (min T.P q.1-i) (min T.R q.2-2*i) b c d
def rowcost(T:Quota)(i b c d:ℕ)(q:naW4):=
 (T.slab i b c d q).sum T.M (T.K-2*i-2*(b+c+d)) (T.count i b c d) i
def pick(T:Quota)(i b c d:ℕ):=
 bestRow (T.rowcost i b c d) (T.choices i c d)
def Ok(T:Quota)(i a b c d:ℕ):=
 i≤T.N∧i+a+b+c+d≤T.D∧4*i+b+2*c+3*d≤T.W∧i+d≤T.H ∧
 i+c+d≤T.P∧2*i+c+2*d≤T.R∧2*i+a+b+c+d+(b+c+d)≤T.K∧T.choices i c d≠[]
def price(T:Quota)(i a b c d:ℕ):=
 let q:=T.pick i b c d
 due i T.M (T.W-4*i) (min T.H (q.2/2)-i) (min T.P q.1-i) (min T.R q.2-2*i) (T.K-2*i) a b c d
theorem nmS1{S:Submodule k (Stream k)}{T:Quota}{q:naW4}
  (ok:T.Ok i a b c d)(hq:q∈T.choices i c d)
  (ih:∀j,j< i→ ∀{a b c d h},T.Ok j a b c d→atom α j h a b c d∈S)
  {x:Stream k}(ht:Pack α (i+a+b+c+d) (i+(T.K-2*i)-(a+b+c+d)) (4*i+(T.W-4*i))
    (i+(min T.H (q.2/2)-i)) (i+(min T.P q.1-i)) (2*i+(min T.R q.2-2*i)) i x):x∈S:=by
 obtain⟨h₁,h₂,h₃⟩:=choices_ok.mp hq
 induction ht with
 | zero=>exact S.zero_mem
 | add _ _ h₁ h₂=>exact S.add_mem h₁ h₂
 | sub _ _ h₁ h₂=>exact S.sub_mem h₁ h₂
 | base j h a' b' c' d' _ _ _ _ _ _ hj=>
  apply ih j hj
  unfold Ok at *
  refine⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
  exact List.ne_nil_of_mem (choices_ok.mpr ⟨h₁,by omega,by omega⟩)
variable{S:Submodule k (Stream k)}{T:Quota}
theorem reduce(kill:∀x:Stream k,(∀y,lineX α^T.M∣x y)→x∈S)
  (paid:∀i h a b c d,T.Ok i a b c d→h<T.price i a b c d→atom α i h a b c d∈S)
  (ok:T.Ok i a b c d):atom α i h a b c d∈S:=by
 induction i using Nat.strong_induction_on generalizing h a b c d with
 | ind i ih=>
  suffices ∀u v h a b c d,T.Ok i a b c d→T.W-(b+2*c+3*d)<u→T.R-(c+2*d)<v →
    atom α i h a b c d∈S from this (T.W+1) (T.R+1) _ _ _ _ _ ok (by omega) (by omega)
  clear ok h a b c d
  intro u
  induction u with
  | zero=>intros;omega
  | succ u hu=>
   intro v
   induction v with
   | zero=>intros;omega
   | succ v hv=>
    intro h a b c d ht he hf
    by_cases hh:h<T.price i a b c d
    · exact paid _ _ _ _ _ _ ht hh
    have h₀:T.Ok i a b c d:=ht
    let pt:=T.pick i b c d
    have sel:pt∈T.choices i c d:=bestRow_mem _ _ ht.2.2.2.2.2.2.2
    obtain⟨hs₁,hs₂,hs₃⟩:=choices_ok.mp sel
    unfold Ok at ht
    change ¬h<due i T.M (T.W-4*i) (min T.H (pt.2/2)-i)
     (min T.P pt.1-i) (min T.R pt.2-2*i) (T.K-2*i) a b c d at hh
    refine exchange (by omega) (by omega) (by omega) (by omega) (by omega) (le_of_not_gt hh)
     kill (fun _ hx=>nmS1 h₀ sel ih hx) ?_
    intro h' a' b' c' d' hd hw hw' hr h₁ h₂ h₃ h₄
    have ht':T.Ok i a' b' c' d':=by
     unfold Ok
     refine⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
     exact List.ne_nil_of_mem (choices_ok.mpr ⟨hs₁,by omega,by omega⟩)
    by_cases hm:b+2*c+3*d=b'+2*c'+3*d'
    · exact hv _ _ _ _ _ ht' (by omega) (by omega)
    exact hu (T.R+1) _ _ _ _ _ ht' (by omega) (by omega)
end Quota
end Aster71.Contact.Mix
end
end PartP16MixSpan
end
section
section PartP16MixRows
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Mix
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:Form k}{α β:k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Quota
variable{T:Quota}{x:Shape}
instance (T:Quota) (i a b c d:ℕ):Decidable (T.Ok i a b c d):=by
 unfold Ok
 infer_instance
def tiles(T:Quota)(i:ℕ):=(entries (T.D-i) (T.W-4*i) (T.H-i)).filter
 (fun x=>T.Ok i (x 0) (x 1) (x 2) (x 3))
theorem tile:x∈T.tiles i↔T.Ok i (x 0) (x 1) (x 2) (x 3):=by
 rw[tiles,mem_filter,entry,deg_eq,ord_eq]
 unfold Ok
 by_cases hx:T.choices i (x 2) (x 3)=[]<;>simp only[ne_eq,hx,not_true_eq_false,not_false_eq_true,and_false,false_and,and_true]<;>omega
def charge(T:Quota)(i:ℕ)(x:Shape):=T.price i (x 0) (x 1) (x 2) (x 3)
def bill(T:Quota)(i:ℕ):= ∑x∈T.tiles i,T.charge i x
def ceiling(T:Quota)(i:ℕ):=T.M*178295-i*132145
def size(T:Quota)(i:ℕ):= ∑x∈T.tiles i,(T.ceiling i-132145*x.degree)
def clipped(T:Quota)(i:ℕ)(f:ℕ→ℕ→ℕ→ℕ)(b c d:ℕ):=
 if T.Ok i 0 b c d then f b c d else 0
theorem form(T:Quota)(i:ℕ)(F:Shape→ℕ)(f:ℕ→ℕ→ℕ→ℕ)
  (hs:∀b c d,T.Ok i 0 b c d →
   f b c d= ∑a∈range (T.count i b c d),F (vec a b c d)):
  rows (T.W-4*i) (T.H-i) (T.clipped i f)= ∑x∈T.tiles i,F x:=by
 rw[tiles,sum_filter]
 refine rows_eq fun b c d _ _=> ?_
 have eq (a:ℕ):T.Ok i (vec a b c d 0) (vec a b c d 1) (vec a b c d 2) (vec a b c d 3)↔
   T.Ok i 0 b c d∧a<T.count i b c d:=by
  change T.Ok i a b c d↔_
  unfold Ok count
  by_cases hx:T.choices i c d=[]<;>simp only[ne_eq,hx,not_true_eq_false,not_false_eq_true,and_false,false_and,and_true]<;>omega
 by_cases h:T.Ok i 0 b c d
 · rw[clipped,if_pos h,hs _ _ _ h]
   have hn:T.count i b c d≤(T.D-i)+1-(b+c+d):=by unfold count;omega
   refine Eq.trans ?_ (sum_subset (range_mono hn) ?_)
   · refine sum_congr rfl fun a ha=> ?_
     rw[if_pos ((eq a).mpr ⟨h,mem_range.mp ha⟩)]
   intro a ha he
   rw[if_neg (fun hx=>he (mem_range.mpr ((eq a).mp hx).2))]
 rw[clipped,if_neg h]
 exact(sum_eq_zero fun a _=>if_neg (fun hx=>h ((eq a).mp hx).1)).symm
def area(T:Quota)(i b c d:ℕ):=
 ramp (T.ceiling i-(b+c+d)*132145) 132145 (T.count i b c d)
def cost(T:Quota)(i b c d:ℕ):=
 T.rowcost i b c d (T.pick i b c d)
theorem area_eq(T:Quota)(i:ℕ):
  rows (T.W-4*i) (T.H-i) (T.clipped i (T.area i))=T.size i:=by
 refine T.form i _ _ ?_
 intro b c d hw
 rw[area,ramp_eq (by decide)]
 refine sum_congr rfl fun a _=> ?_
 rw[deg_eq,←Nat.sub_add_eq]
 change T.ceiling i-((b+c+d)*132145+a*132145)=T.ceiling i-132145*(a+b+c+d)
 rw[show(b+c+d)*132145+a*132145=132145*(a+b+c+d) by ring]
theorem cost_eq(T:Quota)(i:ℕ):
  rows (T.W-4*i) (T.H-i) (T.clipped i (T.cost i))=T.bill i:=by
 refine T.form i _ _ ?_
 intro b c d hw
 change (T.slab i b c d (T.pick i b c d)).sum T.M (T.K-2*i-2*(b+c+d)) (T.count i b c d) i=_
 exact Line.sum_eq _ _ _ (by unfold count;omega)
def subrow(T:Quota)(i:ℕ)(f:ℕ→ℕ→ℕ→ℕ)(d:ℕ):=
 if d≤T.H-i then
  loop (fun c=>loop (fun b=>T.clipped i f b c d) (T.W-4*i-3*d-2*c+1))
   ((T.W-4*i-3*d)/2+1) else 0
end Quota
end Aster71.Contact.Mix
end
end PartP16MixRows
end
section
section PartP16MixTable
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Mix
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:Form k}{α β:k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Quota
theorem tabulate(T:Quota)(i:ℕ)(A B:ℕ→ℕ)
  (ht:∀d:ℕ,d<(T.W-4*i)/3+1 →
   T.subrow i (T.area i) d=A d∧T.subrow i (T.cost i) d=B d):
  T.size i=loop A ((T.W-4*i)/3+1)∧T.bill i=loop B ((T.W-4*i)/3+1):=by
 rw[←area_eq,←cost_eq]
 unfold rows
 rw[loop_eq,loop_eq,loop_eq,loop_eq]
 exact⟨sum_congr rfl fun d hd=>(ht _ (mem_range.mp hd)).1,
  sum_congr rfl fun d hd=>(ht _ (mem_range.mp hd)).2⟩
def quartic:Quota:=⟨233,103,29,46,293,58,1,173⟩
def extra:Quota:=⟨95,47,13,23,121,26,8,71⟩
end Quota
end Aster71.Contact.Mix
end
end PartP16MixTable
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 15500000
set_option maxRecDepth 24000
open Finset
namespace Aster71.Contact.Mix.Quota.quartic
def a1(d:ℕ):=([5679906714625,5381208524250,5088366565555,4785692902900,4488962394280,4198303333120,3936810781995,3681893268105,3433680406325,3192301811530,2943811955045,2702265807800,2467792191800,2240519929050,2044540551105,1856272459145,1675845796625,1503390707000,1339037333725,1170619930480,1010436734320,858617227975,715291333900,580590735725,454649231400,337602733195,229589267700,130748975825,41224112800,0,0,0,0,0]:List ℕ)[d]?.getD 0
def b1(d:ℕ):=([19062191,18310257,17560164,16748073,15934876,15119934,14397013,13675795,12956841,12240479,11466402,10693509,9922162,9153046,8494487,7844723,7205207,6577291,5962447,5303307,4657917,4027889,3415054,2821374,2248950,1700021,1176964,682294,218664,0,0,0,0,0]:List ℕ)[d]?.getD 0
private def mForce{α:Type}(x:ℕ)(f:ℕ→α):α:=Nat.casesOn (Nat.add x 1) (f 0) f
private theorem mForce_eq{α:Type}(x:ℕ)(f:ℕ→α):mForce x f=f x:=rfl
private def mMin(x y:ℕ):=bif Nat.ble x y then x else y
private theorem mMin_eq(x y:ℕ):mMin x y=min x y:=by
 unfold mMin;by_cases h:x≤y
 · rw[Nat.ble_eq.mpr h,min_eq_left h];rfl
 · have hf:Nat.ble x y=false:=by cases hq:Nat.ble x y;rfl;exact absurd (Nat.ble_eq.mp hq) h
   rw[hf,min_eq_right (Nat.le_of_not_ge h)];rfl
private def mLineSum(L:Line)(m B n i:ℕ):ℕ:=
 mForce L.t₀ fun t0=>
 mForce (JointSeed.reduceR L.e L.f t0) fun sm=>
 mForce (JointSeed.reduceF L.e L.f t0) fun md=>
 mForce (JointSeed.reduceU L.b L.c L.s L.e L.f t0) fun ls=>
 mForce (mMin n (Nat.add (Nat.div B 2) 1)) fun t=>
 mForce (Nat.sub (Nat.add B 1) t) fun u=>
 Nat.sub (Nat.add (JointSeed.clippedRamp m t sm md ls)
   (Nat.sub (JointSeed.reverseRamp m B u sm md ls) (JointSeed.reverseRamp m B (Nat.sub u (Nat.sub n t)) sm md ls)))
  (L.bonus m B n i)
private theorem mLineSum_eq(L:Line)(m B n i:ℕ):mLineSum L m B n i=L.sum m B n i:=by
 unfold mLineSum Line.sum Line.left Line.right Line.small Line.middle Line.last
 simp only[mForce_eq,mMin_eq];rfl
private def mRowCost(T:Quota)(i b c d cnt B:ℕ)(q:naW4):ℕ:=
 mLineSum (T.slab i b c d q) T.M B cnt i
private theorem mRowCost_eq(T:Quota)(i b c d:ℕ)(q:naW4):
  mRowCost T i b c d (T.count i b c d) (T.K-2*i-2*(b+c+d)) q=T.rowcost i b c d q:=by
 unfold mRowCost Quota.rowcost;exact mLineSum_eq ..
private def minOver(f:naW4→ℕ):List naW4→ℕ
 | []=>0
 | [z]=>f z
 | z::zs=>mMin (f z) (minOver f zs)
private theorem minOver_eq(f:naW4→ℕ):∀zs:List naW4,zs≠[]→minOver f zs=f (bestRow f zs)
 | [],h=>absurd rfl h
 | [z],_=>by simp[minOver,bestRow]
 | z::w::ws,_=>by
  have hne:w::ws≠[]:=List.cons_ne_nil _ _
  have ih:=minOver_eq f (w::ws) hne
  change mMin (f z) (minOver f (w::ws)) = f (if (w::ws)=[] ∨ f z ≤ f (bestRow f (w::ws)) then z else bestRow f (w::ws))
  rw[mMin_eq,ih]
  by_cases h:f z ≤ f (bestRow f (w::ws))
  · rw[if_pos (Or.inr h),min_eq_left h]
  · rw[if_neg (by intro ho;rcases ho with h1|h2;exact hne h1;exact h h2),min_eq_right (Nat.le_of_not_ge h)]
private def mLoopB(T:Quota)(i d ceil c:ℕ)(cs:List naW4):ℕ→ℕ→ℕ→ℕ×ℕ
 | 0, aA, aB => (aA, aB)
 | b+1, aA, aB =>
  mForce (Nat.add (Nat.add b c) d) fun bcd=>
  bif Nat.ble (Nat.add i bcd) T.D && Nat.ble (Nat.add (Nat.mul 2 i) (Nat.mul 2 bcd)) T.K then
   mForce (mMin (Nat.sub (Nat.add T.D 1) (Nat.add i bcd)) (Nat.sub (Nat.add T.K 1) (Nat.mul 2 (Nat.add i bcd)))) fun cnt=>
   mForce (Nat.sub (Nat.sub T.K (Nat.mul 2 i)) (Nat.mul 2 bcd)) fun B=>
   mForce (Nat.add aA (ramp (Nat.sub ceil (Nat.mul 132145 bcd)) 132145 cnt)) fun aA'=>
   mForce (Nat.add aB (minOver (mRowCost T i b c d cnt B) cs)) fun aB'=>
   mLoopB T i d ceil c cs b aA' aB'
  else mLoopB T i d ceil c cs b aA aB
private def mLoopC(T:Quota)(i d ceil Wd:ℕ):ℕ→ℕ→ℕ→ℕ×ℕ
 | 0, accA, accB => (accA, accB)
 | c+1, accA, accB =>
  match T.choices i c d with
  | [] => mLoopC T i d ceil Wd c accA accB
  | q::qs =>
   bif Nat.ble (Nat.add (Nat.add i c) d) T.P && Nat.ble (Nat.add (Nat.add (Nat.mul 2 i) c) (Nat.mul 2 d)) T.R then
    match mLoopB T i d ceil c (q::qs) (Nat.add (Nat.sub Wd (Nat.mul 2 c)) 1) accA accB with
    | (accA', accB') => mLoopC T i d ceil Wd c accA' accB'
   else mLoopC T i d ceil Wd c accA accB
private def mSubPair(T:Quota)(i d:ℕ):ℕ×ℕ:=
 bif Nat.ble d (Nat.sub T.H i) && Nat.ble i T.N && Nat.ble (Nat.add i d) T.H && Nat.ble (Nat.add (Nat.mul 4 i) (Nat.mul 3 d)) T.W then
  mForce (T.ceiling i) fun ceil=>
  mForce (Nat.sub (Nat.sub T.W (Nat.mul 4 i)) (Nat.mul 3 d)) fun Wd=>
  mLoopC T i d ceil Wd (Nat.add (Nat.div Wd 2) 1) 0 0
 else (0,0)
private theorem mLoopB_eq(T:Quota)(i d c:ℕ)(cs:List naW4)(hcs:cs=T.choices i c d)(hne:cs≠[])
  (hiN:i≤T.N)(hiH:i+d≤T.H)(hiP:i+c+d≤T.P)(hiR:2*i+c+2*d≤T.R)(hcW:4*i+2*c+3*d≤T.W):
  ∀(n aA aB:ℕ)(hn:n≤T.W-4*i-3*d-2*c+1),
   mLoopB T i d (T.ceiling i) c cs n aA aB =
   (aA + loop (fun b=>T.clipped i (T.area i) b c d) n,
    aB + loop (fun b=>T.clipped i (T.cost i) b c d) n):=by
 have hbf (b:Bool){α:Type}(x y:α):(bif b then x else y)=(if b=true then x else y):=by cases b<;>rfl
 have ha (x y:ℕ):Nat.add x y=x+y:=rfl
 have hm (x y:ℕ):Nat.mul x y=x*y:=rfl
 have hs (x y:ℕ):Nat.sub x y=x-y:=rfl
 intro n;induction n with
 | zero=>intro aA aB _;simp[mLoopB,loop]
 | succ b ih=>
  intro aA aB hn
  unfold mLoopB
  simp only[mForce_eq,mMin_eq,hbf]
  have hok:((Nat.ble (Nat.add i (Nat.add (Nat.add b c) d)) T.D &&
    Nat.ble (Nat.add (Nat.mul 2 i) (Nat.mul 2 (Nat.add (Nat.add b c) d))) T.K) = true) ↔ T.Ok i 0 b c d:=by
   simp only[Bool.and_eq_true,Nat.ble_eq,ha,hm,hs,Quota.Ok,←hcs]
   constructor
   · intro h;exact⟨hiN,by omega,by omega,hiH,hiP,hiR,by omega,hne⟩
   · intro h;omega
  by_cases h:T.Ok i 0 b c d
  · rw[if_pos (hok.mpr h),ih _ _ (by omega)]
    have hfun:mRowCost T i b c d (T.count i b c d) (T.K-2*i-2*(b+c+d)) = T.rowcost i b c d:=
     funext (mRowCost_eq T i b c d)
    have hmin:minOver (mRowCost T i b c d (T.count i b c d) (T.K-2*i-2*(b+c+d))) cs = T.cost i b c d:=by
     rw[hfun,minOver_eq _ _ hne,Quota.cost,Quota.pick,←hcs]
    have hlp (f:ℕ→ℕ)(n:ℕ):loop f (n+1)=loop f n + f n:=rfl
    have hcnt:min (T.D+1-(i+(b+c+d))) (T.K+1-2*(i+(b+c+d)))=T.count i b c d:=by unfold Quota.count;congr 1<;>omega
    have hmul:132145*(b+c+d)=(b+c+d)*132145:=Nat.mul_comm ..
    simp only[ha,hm,hs,hcnt,hmul,hmin]
    rw[hlp,hlp]; unfold Quota.clipped; rw[if_pos h,if_pos h]
    simp only[Quota.area]; exact Prod.ext (by omega) (by omega)
  · rw[if_neg (fun ht=>h (hok.mp ht)),ih _ _ (by omega)]
    have hlp (f:ℕ→ℕ)(n:ℕ):loop f (n+1)=loop f n + f n:=rfl
    rw[hlp,hlp]; unfold Quota.clipped; rw[if_neg h,if_neg h]; simp
private theorem mLoopC_eq(T:Quota)(i d:ℕ)(hiN:i≤T.N)(hiH:i+d≤T.H)(hd:d≤T.H-i)(hW:4*i+3*d≤T.W):
  ∀(n accA accB:ℕ)(hn:n≤(T.W-4*i-3*d)/2+1),
   mLoopC T i d (T.ceiling i) (T.W-4*i-3*d) n accA accB =
   (accA + loop (fun c=>loop (fun b=>T.clipped i (T.area i) b c d) (T.W-4*i-3*d-2*c+1)) n,
    accB + loop (fun c=>loop (fun b=>T.clipped i (T.cost i) b c d) (T.W-4*i-3*d-2*c+1)) n):=by
 have hbf (b:Bool){α:Type}(x y:α):(bif b then x else y)=(if b=true then x else y):=by cases b<;>rfl
 have ha (x y:ℕ):Nat.add x y=x+y:=rfl
 have hm (x y:ℕ):Nat.mul x y=x*y:=rfl
 have hs (x y:ℕ):Nat.sub x y=x-y:=rfl
 intro n;induction n with
 | zero=>intro accA accB _;simp[mLoopC,loop]
 | succ c ih=>
  intro accA accB hn
  unfold mLoopC
  cases hcs:T.choices i c d with
  | nil=>
   dsimp only; rw[ih _ _ (by omega)]
   have hz (f:ℕ→ℕ→ℕ→ℕ):loop (fun b=>T.clipped i f b c d) (T.W-4*i-3*d-2*c+1)=0:=by
    rw[loop_eq];apply Finset.sum_eq_zero;intro b _;unfold Quota.clipped Quota.Ok;rw[if_neg];intro ho;exact ho.2.2.2.2.2.2.2 hcs
   have hlp (f:ℕ→ℕ)(n:ℕ):loop f (n+1)=loop f n + f n:=rfl
   rw[hlp _ c,hlp _ c,hz,hz];simp
  | cons q qs=>
   dsimp only; rw[hbf]
   by_cases hpr:i+c+d≤T.P ∧ 2*i+c+2*d≤T.R
   · have hcond:(Nat.ble (Nat.add (Nat.add i c) d) T.P && Nat.ble (Nat.add (Nat.add (Nat.mul 2 i) c) (Nat.mul 2 d)) T.R)=true:=by
      simp only[Bool.and_eq_true,Nat.ble_eq,ha,hm];exact hpr
     rw[if_pos hcond]
     have hcW:4*i+2*c+3*d≤T.W:=by omega
     have hbl:Nat.add (Nat.sub (T.W-4*i-3*d) (Nat.mul 2 c)) 1 = T.W-4*i-3*d-2*c+1:=rfl
     rw[hbl,mLoopB_eq T i d c (q::qs) hcs.symm (List.cons_ne_nil _ _) hiN hiH hpr.1 hpr.2 hcW _ accA accB (le_refl _)]
     dsimp only
     rw[ih _ _ (by omega)]
     have hlp (f:ℕ→ℕ)(n:ℕ):loop f (n+1)=loop f n + f n:=rfl
     rw[hlp _ c,hlp _ c];exact Prod.ext (by omega) (by omega)
   · have hcond:¬((Nat.ble (Nat.add (Nat.add i c) d) T.P && Nat.ble (Nat.add (Nat.add (Nat.mul 2 i) c) (Nat.mul 2 d)) T.R)=true):=by
      simp only[Bool.and_eq_true,Nat.ble_eq,ha,hm];exact hpr
     rw[if_neg hcond,ih _ _ (by omega)]
     have hz (f:ℕ→ℕ→ℕ→ℕ):loop (fun b=>T.clipped i f b c d) (T.W-4*i-3*d-2*c+1)=0:=by
      rw[loop_eq];apply Finset.sum_eq_zero;intro b _;unfold Quota.clipped Quota.Ok;rw[if_neg];intro ho;exact hpr ⟨ho.2.2.2.2.1,ho.2.2.2.2.2.1⟩
     have hlp (f:ℕ→ℕ)(n:ℕ):loop f (n+1)=loop f n + f n:=rfl
     rw[hlp _ c,hlp _ c,hz,hz];simp
private theorem mSubPair_eq(T:Quota)(i d:ℕ):
  mSubPair T i d=(T.subrow i (T.area i) d, T.subrow i (T.cost i) d):=by
 have hbf (b:Bool){α:Type}(x y:α):(bif b then x else y)=(if b=true then x else y):=by cases b<;>rfl
 have ha (x y:ℕ):Nat.add x y=x+y:=rfl
 have hm (x y:ℕ):Nat.mul x y=x*y:=rfl
 have hs (x y:ℕ):Nat.sub x y=x-y:=rfl
 unfold mSubPair Quota.subrow
 rw[hbf]
 by_cases htop:d≤T.H-i ∧ i≤T.N ∧ i+d≤T.H ∧ 4*i+3*d≤T.W
 · have hc:(Nat.ble d (Nat.sub T.H i) && Nat.ble i T.N && Nat.ble (Nat.add i d) T.H && Nat.ble (Nat.add (Nat.mul 4 i) (Nat.mul 3 d)) T.W)=true:=by
    simp only[Bool.and_eq_true,Nat.ble_eq,ha,hm,hs];exact⟨⟨⟨htop.1,htop.2.1⟩,htop.2.2.1⟩,htop.2.2.2⟩
   rw[if_pos hc,if_pos htop.1,if_pos htop.1]
   simp only[mForce_eq]
   have hwd:Nat.sub (Nat.sub T.W (Nat.mul 4 i)) (Nat.mul 3 d) = T.W-4*i-3*d:=rfl
   have hcl:Nat.add (Nat.div (T.W-4*i-3*d) 2) 1 = (T.W-4*i-3*d)/2+1:=rfl
   rw[hwd,hcl,mLoopC_eq T i d htop.2.1 htop.2.2.1 htop.1 htop.2.2.2 _ 0 0 (le_refl _)];simp
 · have hc:¬((Nat.ble d (Nat.sub T.H i) && Nat.ble i T.N && Nat.ble (Nat.add i d) T.H && Nat.ble (Nat.add (Nat.mul 4 i) (Nat.mul 3 d)) T.W)=true):=by
    simp only[Bool.and_eq_true,Nat.ble_eq,ha,hm,hs];omega
   rw[if_neg hc]
   by_cases hd:d≤T.H-i
   · rw[if_pos hd,if_pos hd]
     have hz (f:ℕ→ℕ→ℕ→ℕ):loop (fun c=>loop (fun b=>T.clipped i f b c d) (T.W-4*i-3*d-2*c+1)) ((T.W-4*i-3*d)/2+1)=0:=by
      rw[loop_eq];apply Finset.sum_eq_zero;intro c _;rw[loop_eq];apply Finset.sum_eq_zero;intro b _
      unfold Quota.clipped Quota.Ok;rw[if_neg];omega
     rw[hz,hz]
   · rw[if_neg hd,if_neg hd]
def good1(d:ℕ):Prop:=quartic.subrow 1 (quartic.area 1) d=a1 d∧quartic.subrow 1 (quartic.cost 1) d=b1 d
private theorem good1_iff(d:ℕ):
  (match mSubPair quartic 1 d with | (p1,p2)=>Nat.beq p1 (a1 d) && Nat.beq p2 (b1 d))=true ↔ good1 d:=by
 rw[mSubPair_eq];simp only[Bool.and_eq_true,Nat.beq_eq,good1]
instance (d:ℕ):Decidable (good1 d):=decidable_of_iff _ (good1_iff d)
end Aster71.Contact.Mix.Quota.quartic
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 15500000
set_option maxRecDepth 24000
open Finset
namespace Aster71.Contact.Mix.Quota.quartic
def a0(d:ℕ):=([6056670429355,5752292269360,5453572813325,5160641411835,4855647619095,4556505094050,4263342130125,4001416432195,3745997858655,3497216156525,3255201072825,3003747881875,2759146513825,2521525790680,2291014534445,2093963605825,1904556578925,1722923729345,1549195332685,1383501664545,1211293949775,1047228555750,891434965200,744042737750,605182555120,474987158100,353591401800,241132255650,137748803400,43582243120,0,0,0,0,0]:List ℕ)[d]?.getD 0
def b0(d:ℕ):=([20338766,19575804,18815317,18056739,17227076,16395639,15562081,14829847,14099689,13371809,12646529,11853199,11060356,10268547,9478425,8809615,8149769,7500113,6861993,6236875,5555264,4886634,4232676,3595192,2976110,2377495,1801550,1250616,727172,233835,0,0,0,0,0]:List ℕ)[d]?.getD 0
def good0(d:ℕ):Prop:=quartic.subrow 0 (quartic.area 0) d=a0 d∧quartic.subrow 0 (quartic.cost 0) d=b0 d
private theorem good0_iff(d:ℕ):
  (match mSubPair quartic 0 d with | (p1,p2)=>Nat.beq p1 (a0 d) && Nat.beq p2 (b0 d))=true ↔ good0 d:=by
 rw[mSubPair_eq];simp only[Bool.and_eq_true,Nat.beq_eq,good0]
instance (d:ℕ):Decidable (good0 d):=decidable_of_iff _ (good0_iff d)
end Aster71.Contact.Mix.Quota.quartic
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 15500000
set_option maxRecDepth 24000
open Finset
namespace Aster71.Contact.Mix.Quota.quartic
theorem portion_0_8:good0 8 :=Kq
theorem portion_0_9:good0 9 :=Kq
theorem portion_0_10:good0 10 :=Kq
theorem portion_0_11:good0 11 :=Kq
theorem portion_0_12:good0 12 :=Kq
theorem portion_0_13:good0 13 :=Kq
theorem portion_0_14:good0 14 :=Kq
end Aster71.Contact.Mix.Quota.quartic
end
