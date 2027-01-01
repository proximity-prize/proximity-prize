import ProximityPrize.SubmissionLower.TiltCost7113
import ProximityPrize.SubmissionLower.JointValuesD
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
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
/-- At each power of the fourth derivative, control the degree, the number
of derivative factors, and four weighted sums of their exponents. -/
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
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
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
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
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
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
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
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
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
/-- Select a prefix on which an order-g product fits. -/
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
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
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
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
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
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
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
/- Each admissible pair defines a lower set. For fixed i,b,c,d we can
   use a single pair for the whole a-row. Thus all reductions and earlier
   layers stay in that same lower set, and the outer induction is shared. -/
abbrev naW4:=ℕ×ℕ
def supports(T:Quota):List naW4:=
 if T.W=103 then [(46,49),(43,53),(39,58)] else [(T.P,T.R)]
def choices(T:Quota)(i c d:ℕ):=
 T.supports.filter fun z=>decide (i+c+d≤z.1∧2*i+c+2*d≤z.2)
theorem choices_ok{T:Quota}{q:naW4}:
  q∈T.choices i c d↔q∈T.supports∧i+c+d≤q.1∧2*i+c+2*d≤q.2:=by
 simp only[choices,List.mem_filter,decide_eq_true_eq]
private def guide18(i b c d:ℕ):ℕ:=
 let xs:List ℕ:=if i=0 then [0x15555555555555555500000000000000015555555555555555555000000000000001555555555555555555555000000000000015555555555555555555555500000000000015555555555555555555555555000000000000155555555555555555555555555000000000000156aaaaaaaaaaaaaaaaaaaaaaaaa00000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaa00000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x15555555555555555000000000000000555555555555555555400000000000001555555555555555555550000000000000555555555555555555555540000000000015555555555555555555555550000000000005555555555555555555555555400000000000156aaaaaaaaaaaaaaaaaaaaaaaa0000000000005aaaaaaaaaaaaaaaaaaaaaaaaaa80000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaa80000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa80000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa80000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa80000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa80000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x15555555555555550000000000000015555555555555555500000000000001555555555555555555500000000000015555555555555555555550000000000015555555555555555555555500000000000155555555555555555555555500000000000156aaaaaaaaaaaaaaaaaaaaaaa0000000000016aaaaaaaaaaaaaaaaaaaaaaaaa0000000000016aaaaaaaaaaaaaaaaaaaaaaaaaa0000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x15555555555555500000000000000555555555555555540000000000001555555555555555555000000000000555555555555555555554000000000015555555555555555555555000000000005555555555555555555555540000000000156aaaaaaaaaaaaaaaaaaaaaa000000000005aaaaaaaaaaaaaaaaaaaaaaaa8000000000016aaaaaaaaaaaaaaaaaaaaaaaaa000000000005aaaaaaaaaaaaaaaaaaaaaaaaaa8000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaa000000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaa8000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaa000000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa000000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa000000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x15555555555555000000000000015555555555555550000000000001555555555555555550000000000015555555555555555555000000000015555555555555555555550000000000155555555555555555555550000000000156aaaaaaaaaaaaaaaaaaaaa000000000016aaaaaaaaaaaaaaaaaaaaaaa000000000016aaaaaaaaaaaaaaaaaaaaaaaa000000000016aaaaaaaaaaaaaaaaaaaaaaaaa000000000016aaaaaaaaaaaaaaaaaaaaaaaaaa000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaa000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaa000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaa000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x15555555555550000000000000555555555555554000000000001555555555555555500000000000555555555555555555400000000015555555555555555555500000000005555555555555555555554000000000156aaaaaaaaaaaaaaaaaaaa00000000005aaaaaaaaaaaaaaaaaaaaaa800000000016aaaaaaaaaaaaaaaaaaaaaaa00000000005aaaaaaaaaaaaaaaaaaaaaaaa800000000016aaaaaaaaaaaaaaaaaaaaaaaaa00000000005aaaaaaaaaaaaaaaaaaaaaaaaaa800000000016aaaaaaaaaaaaaaaaaaaaaaaaaaa00000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaa800000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa800000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa800000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x15555555555500000000000015555555555555000000000001555555555555555000000000015555555555555555500000000015555555555555555555000000000155555555555555555555000000000156aaaaaaaaaaaaaaaaaaa00000000016aaaaaaaaaaaaaaaaaaaaa00000000016aaaaaaaaaaaaaaaaaaaaaa00000000016aaaaaaaaaaaaaaaaaaaaaaa00000000016aaaaaaaaaaaaaaaaaaaaaaaa00000000016aaaaaaaaaaaaaaaaaaaaaaaaa00000000016aaaaaaaaaaaaaaaaaaaaaaaaaa00000000016aaaaaaaaaaaaaaaaaaaaaaaaaaa00000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x155555415555550155555540155555550015555555400155555555000155555555400015555555550000155555555540000155555555550000015555555555400000055555555555000000015555555555400000000555555555550000000001555555555540000000000555555555550000000000015555555555400000000000055555555555000000000000555555555555400000000001555555555555550000000000555555555555555540000000015555555555555555550000000005555555555555555555400000000156aaaaaaaaaaaaaaaaaa0000000005aaaaaaaaaaaaaaaaaaaa80000000016aaaaaaaaaaaaaaaaaaaaa0000000005aaaaaaaaaaaaaaaaaaaaaa80000000016aaaaaaaaaaaaaaaaaaaaaaa0000000005aaaaaaaaaaaaaaaaaaaaaaaa80000000016aaaaaaaaaaaaaaaaaaaaaaaaa0000000005aaaaaaaaaaaaaaaaaaaaaaaaaa80000000016aaaaaaaaaaaaaaaaaaaaaaaaaaa0000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaa80000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa80000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x15555550555555501555555500555555550015555555500055555555500015555555550000555555555500001555555555500000555555555550000015555555555500000055555555555500000005555555555550000000055555555555500000000055555555555500000000005555555555550000000000055555555555500000000001555555555555500000000015555555555555550000000015555555555555555500000000155555555555555555500000000156aaaaaaaaaaaaaaaaa0000000016aaaaaaaaaaaaaaaaaaa0000000016aaaaaaaaaaaaaaaaaaaa0000000016aaaaaaaaaaaaaaaaaaaaa0000000016aaaaaaaaaaaaaaaaaaaaaa0000000016aaaaaaaaaaaaaaaaaaaaaaa0000000016aaaaaaaaaaaaaaaaaaaaaaaa0000000016aaaaaaaaaaaaaaaaaaaaaaaaa0000000016aaaaaaaaaaaaaaaaaaaaaaaaaa0000000016aaaaaaaaaaaaaaaaaaaaaaaaaaa0000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x155555541555555501555555540155555555001555555554001555555555000155555555540001555555555500001555555555540000155555555555000001555555555554000001555555555555000000155555555555540000000555555555555500000000155555555555540000000005555555555555000000000555555555555554000000015555555555555555000000005555555555555555540000000156aaaaaaaaaaaaaaaa000000005aaaaaaaaaaaaaaaaaa8000000016aaaaaaaaaaaaaaaaaaa000000005aaaaaaaaaaaaaaaaaaaa8000000016aaaaaaaaaaaaaaaaaaaaa000000005aaaaaaaaaaaaaaaaaaaaaa8000000016aaaaaaaaaaaaaaaaaaaaaaa000000005aaaaaaaaaaaaaaaaaaaaaaaa8000000016aaaaaaaaaaaaaaaaaaaaaaaaa000000005aaaaaaaaaaaaaaaaaaaaaaaaaa8000000016aaaaaaaaaaaaaaaaaaaaaaaaaaa000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaa8000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x155555550555555550155555555005555555550015555555550005555555555000155555555550000555555555550000155555555555000005555555555550000015555555555550000005555555555555000000155555555555550000000555555555555550000000055555555555555000000015555555555555550000000155555555555555550000000156aaaaaaaaaaaaaaa000000016aaaaaaaaaaaaaaaaa000000016aaaaaaaaaaaaaaaaaa000000016aaaaaaaaaaaaaaaaaaa000000016aaaaaaaaaaaaaaaaaaaa000000016aaaaaaaaaaaaaaaaaaaaa000000016aaaaaaaaaaaaaaaaaaaaaa000000016aaaaaaaaaaaaaaaaaaaaaaa000000016aaaaaaaaaaaaaaaaaaaaaaaa000000016aaaaaaaaaaaaaaaaaaaaaaaaa000000016aaaaaaaaaaaaaaaaaaaaaaaaaa000000016aaaaaaaaaaaaaaaaaaaaaaaaaaa000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x15555555415555555501555555554015555555550015555555554001555555555500015555555555400015555555555500001555555555554000015555555555550000015555555555554000001555555555555500000015555555555555400000015555555555555500000005555555555555554000000156aaaaaaaaaaaaaa00000005aaaaaaaaaaaaaaaa800000016aaaaaaaaaaaaaaaaa00000005aaaaaaaaaaaaaaaaaa800000016aaaaaaaaaaaaaaaaaaa00000005aaaaaaaaaaaaaaaaaaaa800000016aaaaaaaaaaaaaaaaaaaaa00000005aaaaaaaaaaaaaaaaaaaaaa800000016aaaaaaaaaaaaaaaaaaaaaaa00000005aaaaaaaaaaaaaaaaaaaaaaaa800000016aaaaaaaaaaaaaaaaaaaaaaaaa00000005aaaaaaaaaaaaaaaaaaaaaaaaaa800000016aaaaaaaaaaaaaaaaaaaaaaaaaaa,0x155555555055555555501555555555005555555555001555555555500055555555555000155555555555000055555555555500001555555555555000005555555555555000001555555555555500000055555555555555000000155555555555555000000156aaaaaaaaaaaaa00000016aaaaaaaaaaaaaaa00000016aaaaaaaaaaaaaaaa00000016aaaaaaaaaaaaaaaaa00000016aaaaaaaaaaaaaaaaaa00000016aaaaaaaaaaaaaaaaaaa00000016aaaaaaaaaaaaaaaaaaaa00000016aaaaaaaaaaaaaaaaaaaaa00000016aaaaaaaaaaaaaaaaaaaaaa00000016aaaaaaaaaaaaaaaaaaaaaaa00000016aaaaaaaaaaaaaaaaaaaaaaaa00000016aaaaaaaaaaaaaaaaaaaaaaaaa00000016aaaaaaaaaaaaaaaaaaaaaaaaaa,0x155555555415555555550155555555540155555555550015555555555400155555555555000155555555555400015555555555550000155555555555540000155555555555550000015555555555555400000156aaaaaaaaaaaa0000005aaaaaaaaaaaaaa80000016aaaaaaaaaaaaaaa0000005aaaaaaaaaaaaaaaa80000016aaaaaaaaaaaaaaaaa0000005aaaaaaaaaaaaaaaaaa80000016aaaaaaaaaaaaaaaaaaa0000005aaaaaaaaaaaaaaaaaaaa80000016aaaaaaaaaaaaaaaaaaaaa0000005aaaaaaaaaaaaaaaaaaaaaa80000016aaaaaaaaaaaaaaaaaaaaaaa0000005aaaaaaaaaaaaaaaaaaaaaaaa80000016aaaaaaaaaaaaaaaaaaaaaaaaa,0x15555555550555555555501555555555500555555555550015555555555500055555555555500015555555555550000555555555555500001555555555555500000556aaaaaaaaaaa0000016aaaaaaaaaaaaa0000016aaaaaaaaaaaaaa0000016aaaaaaaaaaaaaaa0000016aaaaaaaaaaaaaaaa0000016aaaaaaaaaaaaaaaaa0000016aaaaaaaaaaaaaaaaaa0000016aaaaaaaaaaaaaaaaaaa0000016aaaaaaaaaaaaaaaaaaaa0000016aaaaaaaaaaaaaaaaaaaaa0000016aaaaaaaaaaaaaaaaaaaaaa0000016aaaaaaaaaaaaaaaaaaaaaaa0000016aaaaaaaaaaaaaaaaaaaaaaaa,0x15555541555555015555554015555555156aaaaaaa8156aaaaaaaa0156aaaaaaaa80156aaaaaaaaa00156aaaaaaaaa800156aaaaaaaaaa000156aaaaaaaaaa8000155aaaaaaaaaaa000015aaaaaaaaaaaa8000016aaaaaaaaaaaaa000005aaaaaaaaaaaaaa8000016aaaaaaaaaaaaaaa000005aaaaaaaaaaaaaaaa8000016aaaaaaaaaaaaaaaaa000005aaaaaaaaaaaaaaaaaa8000016aaaaaaaaaaaaaaaaaaa000005aaaaaaaaaaaaaaaaaaaa8000016aaaaaaaaaaaaaaaaaaaaa000005aaaaaaaaaaaaaaaaaaaaaa8000016aaaaaaaaaaaaaaaaaaaaaaa,0x1555555055555550155555550055555555156aaaaaaaa055aaaaaaaaa0156aaaaaaaaa0055aaaaaaaaaa00156aaaaaaaaaa00055aaaaaaaaaaa000156aaaaaaaaaaa000056aaaaaaaaaaaa000016aaaaaaaaaaaaa000016aaaaaaaaaaaaaa000016aaaaaaaaaaaaaaa000016aaaaaaaaaaaaaaaa000016aaaaaaaaaaaaaaaaa000016aaaaaaaaaaaaaaaaaa000016aaaaaaaaaaaaaaaaaaa000016aaaaaaaaaaaaaaaaaaaa000016aaaaaaaaaaaaaaaaaaaaa000016aaaaaaaaaaaaaaaaaaaaaa,0x155555541555555501555555540155555555156aaaaaaaa8156aaaaaaaaa0156aaaaaaaaa80156aaaaaaaaaa00156aaaaaaaaaa800156aaaaaaaaaaa00015aaaaaaaaaaaa800016aaaaaaaaaaaaa00005aaaaaaaaaaaaaa800016aaaaaaaaaaaaaaa00005aaaaaaaaaaaaaaaa800016aaaaaaaaaaaaaaaaa00005aaaaaaaaaaaaaaaaaa800016aaaaaaaaaaaaaaaaaaa00005aaaaaaaaaaaaaaaaaaaa800016aaaaaaaaaaaaaaaaaaaaa,0x15555555055555555015555555500555555555156aaaaaaaaa055aaaaaaaaaa0156aaaaaaaaaa0055aaaaaaaaaaa00156aaaaaaaaaaa00056aaaaaaaaaaaa00016aaaaaaaaaaaaa00016aaaaaaaaaaaaaa00016aaaaaaaaaaaaaaa00016aaaaaaaaaaaaaaaa00016aaaaaaaaaaaaaaaaa00016aaaaaaaaaaaaaaaaaa00016aaaaaaaaaaaaaaaaaaa00016aaaaaaaaaaaaaaaaaaaa,0x1555555541555555550155555555401555555555156aaaaaaaaa8156aaaaaaaaaa0156aaaaaaaaaa80156aaaaaaaaaaa0015aaaaaaaaaaaa80016aaaaaaaaaaaaa0005aaaaaaaaaaaaaa80016aaaaaaaaaaaaaaa0005aaaaaaaaaaaaaaaa80016aaaaaaaaaaaaaaaaa0005aaaaaaaaaaaaaaaaaa80016aaaaaaaaaaaaaaaaaaa,0x155555555055555555501555555555005555555555156aaaaaaaaaa055aaaaaaaaaaa0156aaaaaaaaaaa0056aaaaaaaaaaaa0016aaaaaaaaaaaaa0016aaaaaaaaaaaaaa0016aaaaaaaaaaaaaaa0016aaaaaaaaaaaaaaaa0016aaaaaaaaaaaaaaaaa0016aaaaaaaaaaaaaaaaaa,0x15555555541555555555015555555554015555555555156aaaaaaaaaa8156aaaaaaaaaaa015aaaaaaaaaaaa8016aaaaaaaaaaaaa005aaaaaaaaaaaaaa8016aaaaaaaaaaaaaaa005aaaaaaaaaaaaaaaa8016aaaaaaaaaaaaaaaaa,0x1555555555055555555550155555555550055555555555156aaaaaaaaaaa056aaaaaaaaaaaa016aaaaaaaaaaaaa016aaaaaaaaaaaaaa016aaaaaaaaaaaaaaa016aaaaaaaaaaaaaaaa,0x15555555554155555555550155555555554015555555555515aaaaaaaaaaaa816aaaaaaaaaaaaa05aaaaaaaaaaaaaa816aaaaaaaaaaaaaaa,0x1555555555505555555555501555555555550155555555555516aaaaaaaaaaaaa16aaaaaaaaaaaaaa,0x1555555555541555555555550555555555555415555555555555,0x1555555555551555555555555,0x0,0x0,0x0] else [0x115555555555555500000000000000015555555555555555500000000000000155555555555555555550000000000000155555555555555555555500000000000015555555555555555555555500000000000055555555555555555555555550000000000005566aaaaaaaaaaaaaaaaaaaaaa00000000000056aaaaaaaaaaaaaaaaaaaaaaaaa0000000000005aaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x115555555555555000000000000000555555555555555540000000000000155555555555555555500000000000005555555555555555555540000000000015555555555555555555555000000000001555555555555555555555554000000000005566aaaaaaaaaaaaaaaaaaaaa0000000000015aaaaaaaaaaaaaaaaaaaaaaaa8000000000005aaaaaaaaaaaaaaaaaaaaaaaaaa0000000000016aaaaaaaaaaaaaaaaaaaaaaaaaa8000000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaa8000000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8000000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8000000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8000000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x115555555555550000000000000015555555555555550000000000000155555555555555555000000000000155555555555555555550000000000015555555555555555555550000000000055555555555555555555555000000000005566aaaaaaaaaaaaaaaaaaaa0000000000056aaaaaaaaaaaaaaaaaaaaaaa000000000005aaaaaaaaaaaaaaaaaaaaaaaaa000000000005aaaaaaaaaaaaaaaaaaaaaaaaaa000000000005aaaaaaaaaaaaaaaaaaaaaaaaaaa000000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaa000000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaa000000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa000000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa000000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa000000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa000000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa000000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x115555555555500000000000000555555555555554000000000000155555555555555550000000000005555555555555555554000000000015555555555555555555500000000001555555555555555555555400000000005566aaaaaaaaaaaaaaaaaaa000000000015aaaaaaaaaaaaaaaaaaaaaa800000000005aaaaaaaaaaaaaaaaaaaaaaaa000000000016aaaaaaaaaaaaaaaaaaaaaaaa800000000005aaaaaaaaaaaaaaaaaaaaaaaaaa000000000016aaaaaaaaaaaaaaaaaaaaaaaaaa800000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaa000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaa800000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa800000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa000000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa800000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x115555555555000000000000015555555555555000000000000155555555555555500000000000155555555555555555000000000015555555555555555555000000000055555555555555555555500000000005566aaaaaaaaaaaaaaaaaa000000000056aaaaaaaaaaaaaaaaaaaaa00000000005aaaaaaaaaaaaaaaaaaaaaaa00000000005aaaaaaaaaaaaaaaaaaaaaaaa00000000005aaaaaaaaaaaaaaaaaaaaaaaaa00000000005aaaaaaaaaaaaaaaaaaaaaaaaaa00000000005aaaaaaaaaaaaaaaaaaaaaaaaaaa00000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x115555555550000000000000555555555555400000000000155555555555555000000000005555555555555555400000000015555555555555555550000000001555555555555555555540000000005566aaaaaaaaaaaaaaaaa00000000015aaaaaaaaaaaaaaaaaaaa80000000005aaaaaaaaaaaaaaaaaaaaaa00000000016aaaaaaaaaaaaaaaaaaaaaa80000000005aaaaaaaaaaaaaaaaaaaaaaaa00000000016aaaaaaaaaaaaaaaaaaaaaaaa80000000005aaaaaaaaaaaaaaaaaaaaaaaaaa00000000016aaaaaaaaaaaaaaaaaaaaaaaaaa80000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaa80000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa80000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x15555505555550155555500555555500155555550005555555500015555555500005555555550000155555555500000555555555500000055555555550000000555555555500000000555555555500000000055555555550000000000555555555500000000000555555555500000000000055555555550000000000000555555555500000000000015555555555500000000000155555555555550000000000155555555555555500000000015555555555555555500000000055555555555555555550000000005566aaaaaaaaaaaaaaaa00000000056aaaaaaaaaaaaaaaaaaa0000000005aaaaaaaaaaaaaaaaaaaaa0000000005aaaaaaaaaaaaaaaaaaaaaa0000000005aaaaaaaaaaaaaaaaaaaaaaa0000000005aaaaaaaaaaaaaaaaaaaaaaaa0000000005aaaaaaaaaaaaaaaaaaaaaaaaa0000000005aaaaaaaaaaaaaaaaaaaaaaaaaa0000000005aaaaaaaaaaaaaaaaaaaaaaaaaaa0000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x15555541555555015555554015555555001555555540015555555500015555555540001555555555000015555555554000015555555555000001555555555540000005555555555500000001555555555540000000055555555555000000000155555555554000000000055555555555000000000001555555555540000000000155555555555500000000005555555555555540000000015555555555555555000000001555555555555555554000000005566aaaaaaaaaaaaaaa0000000015aaaaaaaaaaaaaaaaaa8000000005aaaaaaaaaaaaaaaaaaaa0000000016aaaaaaaaaaaaaaaaaaaa8000000005aaaaaaaaaaaaaaaaaaaaaa0000000016aaaaaaaaaaaaaaaaaaaaaa8000000005aaaaaaaaaaaaaaaaaaaaaaaa0000000016aaaaaaaaaaaaaaaaaaaaaaaa8000000005aaaaaaaaaaaaaaaaaaaaaaaaaa0000000016aaaaaaaaaaaaaaaaaaaaaaaaaa8000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000016aaaaaaaaaaaaaaaaaaaaaaaaaaaa8000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x1555555055555550155555550055555555001555555550005555555550001555555555000055555555550000155555555550000055555555555000001555555555550000005555555555550000000555555555555000000005555555555550000000005555555555550000000000555555555555000000000155555555555550000000015555555555555550000000055555555555555555000000005566aaaaaaaaaaaaaa0000000056aaaaaaaaaaaaaaaaa000000005aaaaaaaaaaaaaaaaaaa000000005aaaaaaaaaaaaaaaaaaaa000000005aaaaaaaaaaaaaaaaaaaaa000000005aaaaaaaaaaaaaaaaaaaaaa000000005aaaaaaaaaaaaaaaaaaaaaaa000000005aaaaaaaaaaaaaaaaaaaaaaaa000000005aaaaaaaaaaaaaaaaaaaaaaaaa000000005aaaaaaaaaaaaaaaaaaaaaaaaaa000000005aaaaaaaaaaaaaaaaaaaaaaaaaaa000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaa000000005aaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x15555554155555550155555554015555555500155555555400155555555500015555555554000155555555550000155555555554000015555555555500000155555555555400000155555555555500000015555555555554000000055555555555550000000015555555555554000000015555555555555500000001555555555555555400000005566aaaaaaaaaaaaa000000015aaaaaaaaaaaaaaaa800000005aaaaaaaaaaaaaaaaaa000000016aaaaaaaaaaaaaaaaaa800000005aaaaaaaaaaaaaaaaaaaa000000016aaaaaaaaaaaaaaaaaaaa800000005aaaaaaaaaaaaaaaaaaaaaa000000016aaaaaaaaaaaaaaaaaaaaaa800000005aaaaaaaaaaaaaaaaaaaaaaaa000000016aaaaaaaaaaaaaaaaaaaaaaaa800000005aaaaaaaaaaaaaaaaaaaaaaaaaa000000016aaaaaaaaaaaaaaaaaaaaaaaaaa800000005aaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x15555555055555555015555555500555555555001555555555000555555555500015555555555000055555555555000015555555555500000555555555555000001555555555555000000555555555555500000015555555555555000000055555555555555000000055555555555555500000005566aaaaaaaaaaaa000000056aaaaaaaaaaaaaaa00000005aaaaaaaaaaaaaaaaa00000005aaaaaaaaaaaaaaaaaa00000005aaaaaaaaaaaaaaaaaaa00000005aaaaaaaaaaaaaaaaaaaa00000005aaaaaaaaaaaaaaaaaaaaa00000005aaaaaaaaaaaaaaaaaaaaaa00000005aaaaaaaaaaaaaaaaaaaaaaa00000005aaaaaaaaaaaaaaaaaaaaaaaa00000005aaaaaaaaaaaaaaaaaaaaaaaaa00000005aaaaaaaaaaaaaaaaaaaaaaaaaa00000005aaaaaaaaaaaaaaaaaaaaaaaaaaa,0x1555555541555555550155555555401555555555001555555555400155555555550001555555555540001555555555550000155555555555400001555555555555000001555555555555400000155555555555550000001555555555555540000005566aaaaaaaaaaa00000015aaaaaaaaaaaaaa80000005aaaaaaaaaaaaaaaa00000016aaaaaaaaaaaaaaaa80000005aaaaaaaaaaaaaaaaaa00000016aaaaaaaaaaaaaaaaaa80000005aaaaaaaaaaaaaaaaaaaa00000016aaaaaaaaaaaaaaaaaaaa80000005aaaaaaaaaaaaaaaaaaaaaa00000016aaaaaaaaaaaaaaaaaaaaaa80000005aaaaaaaaaaaaaaaaaaaaaaaa00000016aaaaaaaaaaaaaaaaaaaaaaaa80000005aaaaaaaaaaaaaaaaaaaaaaaaaa,0x15555555505555555550155555555500555555555500155555555550005555555555500015555555555500005555555555550000155555555555500000555555555555500000155555555555550000005566aaaaaaaaaa00000056aaaaaaaaaaaaa0000005aaaaaaaaaaaaaaa0000005aaaaaaaaaaaaaaaa0000005aaaaaaaaaaaaaaaaa0000005aaaaaaaaaaaaaaaaaa0000005aaaaaaaaaaaaaaaaaaa0000005aaaaaaaaaaaaaaaaaaaa0000005aaaaaaaaaaaaaaaaaaaaa0000005aaaaaaaaaaaaaaaaaaaaaa0000005aaaaaaaaaaaaaaaaaaaaaaa0000005aaaaaaaaaaaaaaaaaaaaaaaa0000005aaaaaaaaaaaaaaaaaaaaaaaaa,0x15555555541555555555015555555554015555555555001555555555540015555555555500015555555555540001555555555555000015555555555554000015566aaaaaaaaa0000015aaaaaaaaaaaa8000005aaaaaaaaaaaaaa0000016aaaaaaaaaaaaaa8000005aaaaaaaaaaaaaaaa0000016aaaaaaaaaaaaaaaa8000005aaaaaaaaaaaaaaaaaa0000016aaaaaaaaaaaaaaaaaa8000005aaaaaaaaaaaaaaaaaaaa0000016aaaaaaaaaaaaaaaaaaaa8000005aaaaaaaaaaaaaaaaaaaaaa0000016aaaaaaaaaaaaaaaaaaaaaa8000005aaaaaaaaaaaaaaaaaaaaaaaa,0x155555055555501555555005555555156aaaaaaa055aaaaaaaa0156aaaaaaaa0055aaaaaaaaa00156aaaaaaaaa00055aaaaaaaaaa000155aaaaaaaaaa0000555aaaaaaaaaa0000156aaaaaaaaaaa000005aaaaaaaaaaaaa000005aaaaaaaaaaaaaa000005aaaaaaaaaaaaaaa000005aaaaaaaaaaaaaaaa000005aaaaaaaaaaaaaaaaa000005aaaaaaaaaaaaaaaaaa000005aaaaaaaaaaaaaaaaaaa000005aaaaaaaaaaaaaaaaaaaa000005aaaaaaaaaaaaaaaaaaaaa000005aaaaaaaaaaaaaaaaaaaaaa000005aaaaaaaaaaaaaaaaaaaaaaa,0x15555541555555015555554015555555156aaaaaaa8156aaaaaaaa0156aaaaaaaa80156aaaaaaaaa00156aaaaaaaaa800156aaaaaaaaaa000156aaaaaaaaaa800015aaaaaaaaaaaa000016aaaaaaaaaaaa800005aaaaaaaaaaaaaa000016aaaaaaaaaaaaaa800005aaaaaaaaaaaaaaaa000016aaaaaaaaaaaaaaaa800005aaaaaaaaaaaaaaaaaa000016aaaaaaaaaaaaaaaaaa800005aaaaaaaaaaaaaaaaaaaa000016aaaaaaaaaaaaaaaaaaaa800005aaaaaaaaaaaaaaaaaaaaaa,0x1555555055555550155555550055555555156aaaaaaaa055aaaaaaaaa0156aaaaaaaaa0055aaaaaaaaaa00156aaaaaaaaaa00055aaaaaaaaaaa00015aaaaaaaaaaaa00005aaaaaaaaaaaaa00005aaaaaaaaaaaaaa00005aaaaaaaaaaaaaaa00005aaaaaaaaaaaaaaaa00005aaaaaaaaaaaaaaaaa00005aaaaaaaaaaaaaaaaaa00005aaaaaaaaaaaaaaaaaaa00005aaaaaaaaaaaaaaaaaaaa00005aaaaaaaaaaaaaaaaaaaaa,0x155555541555555501555555540155555555156aaaaaaaa8156aaaaaaaaa0156aaaaaaaaa80156aaaaaaaaaa00156aaaaaaaaaa80015aaaaaaaaaaaa00016aaaaaaaaaaaa80005aaaaaaaaaaaaaa00016aaaaaaaaaaaaaa80005aaaaaaaaaaaaaaaa00016aaaaaaaaaaaaaaaa80005aaaaaaaaaaaaaaaaaa00016aaaaaaaaaaaaaaaaaa80005aaaaaaaaaaaaaaaaaaaa,0x15555555055555555015555555500555555555156aaaaaaaaa055aaaaaaaaaa0156aaaaaaaaaa0055aaaaaaaaaaa0015aaaaaaaaaaaa0005aaaaaaaaaaaaa0005aaaaaaaaaaaaaa0005aaaaaaaaaaaaaaa0005aaaaaaaaaaaaaaaa0005aaaaaaaaaaaaaaaaa0005aaaaaaaaaaaaaaaaaa0005aaaaaaaaaaaaaaaaaaa,0x1555555541555555550155555555401555555555156aaaaaaaaa8156aaaaaaaaaa0156aaaaaaaaaa8015aaaaaaaaaaaa0016aaaaaaaaaaaa8005aaaaaaaaaaaaaa0016aaaaaaaaaaaaaa8005aaaaaaaaaaaaaaaa0016aaaaaaaaaaaaaaaa8005aaaaaaaaaaaaaaaaaa,0x155555555055555555501555555555005555555555156aaaaaaaaaa055aaaaaaaaaaa015aaaaaaaaaaaa005aaaaaaaaaaaaa005aaaaaaaaaaaaaa005aaaaaaaaaaaaaaa005aaaaaaaaaaaaaaaa005aaaaaaaaaaaaaaaaa,0x15555555541555555555015555555554015555555555156aaaaaaaaaa815aaaaaaaaaaaa016aaaaaaaaaaaa805aaaaaaaaaaaaaa016aaaaaaaaaaaaaa805aaaaaaaaaaaaaaaa,0x155555555505555555555015555555555005555555555515aaaaaaaaaaaa05aaaaaaaaaaaaa05aaaaaaaaaaaaaa05aaaaaaaaaaaaaaa,0x15555555554155555555550155555555554055555555555516aaaaaaaaaaaa85aaaaaaaaaaaaaa,0x15555555555055555555555055555555555505555555555555,0x155555555554555555555555,0x0,0x0,0x0,0x0]
 let w:=103-4*i-3*d
 ((xs.getD d 0) >>> (2*(c*(w+2-c)+b)))%4
private def choose18:ℕ→List naW4→naW4
 | _,[]=>(0,0)
 | 0,z::_=>z
 | _+1,[z]=>z
 | t+1,_::w::zs=>choose18 t (w::zs)
private theorem choose18_mem(t:ℕ)(xs:List naW4)(h:xs≠[]):choose18 t xs∈xs:=by
 induction t generalizing xs with
 | zero=>
  cases xs with
  | nil=>exact(h rfl).elim
  | cons a as=>simp[choose18]
 | succ t ih=>
  cases xs with
  | nil=>exact(h rfl).elim
  | cons a as=>
   cases as with
   | nil=>simp[choose18]
   | cons b bs=>
    rw[choose18]
    exact List.mem_cons_of_mem _ (ih (b::bs) (by simp))
def count(T:Quota)(i b c d:ℕ):=
 min (T.D+1-(i+b+c+d)) (T.K+1-2*(i+b+c+d))
def slab(T:Quota)(i b c d:ℕ)(q:naW4):Line:=
 lane (T.W-4*i) (min T.H (q.2/2)-i) (min T.P q.1-i) (min T.R q.2-2*i) b c d
def rowcost(T:Quota)(i b c d:ℕ)(q:naW4):=
 (T.slab i b c d q).sum T.M (T.K-2*i-2*(b+c+d)) (T.count i b c d) i
def pick(T:Quota)(i b c d:ℕ):=
 choose18 (if T.W=103 then guide18 i b c d else 0) (T.choices i c d)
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
    have sel:pt∈T.choices i c d:=choose18_mem _ _ ht.2.2.2.2.2.2.2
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
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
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
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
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
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 15500000
set_option maxRecDepth 24000
open Finset
namespace Aster71.Contact.Mix.Quota.quartic
def a1(d:ℕ):=([5679906714625,5381208524250,5088366565555,4785692902900,4488962394280,4198303333120,3936810781995,3681893268105,3433680406325,3192301811530,2943811955045,2702265807800,2467792191800,2240519929050,2044540551105,1856272459145,1675845796625,1503390707000,1339037333725,1170619930480,1010436734320,858617227975,715291333900,580590735725,454649231400,337602733195,229589267700,130748975825,41224112800,0,0,0,0,0]:List ℕ)[d]?.getD 0
def b1(d:ℕ):=([19062191,18310257,17560164,16748073,15934876,15119934,14397013,13675795,12956841,12240479,11466402,10693509,9922162,9153046,8494487,7844723,7205207,6577291,5962447,5303307,4657917,4027889,3415054,2821374,2248950,1700021,1176964,682294,218664,0,0,0,0,0]:List ℕ)[d]?.getD 0
def good1(d:ℕ):Prop:=quartic.subrow 1 (quartic.area 1) d=a1 d∧quartic.subrow 1 (quartic.cost 1) d=b1 d
instance (d:ℕ):Decidable (good1 d):=by unfold good1;infer_instance
end Aster71.Contact.Mix.Quota.quartic
end
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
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
instance (d:ℕ):Decidable (good0 d):=by unfold good0;infer_instance
end Aster71.Contact.Mix.Quota.quartic
end
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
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
