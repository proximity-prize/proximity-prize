import ProximityPrize.SubmissionLower.JointSeedRows19
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
section PartP16MixBase
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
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
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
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
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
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
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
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
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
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
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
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
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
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
The degree ceilings reserve the height needed for all earlier derivatives. -/
section PartP16MixSpan
set_option maxHeartbeats 6500000
set_option maxRecDepth 18000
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
 depth:ℕ
namespace Quota
/- Each admissible pair defines a lower set. For fixed i,b,c,d we can
   use a single pair for the whole a-row. Thus all reductions and earlier
   layers stay in that same lower set, and the outer induction is shared. -/
abbrev Shelf18:=ℕ×ℕ
def supports(T:Quota):List Shelf18:=
 if T.W=103 then [(46,49),(43,53),(39,58)] else [(T.P,T.R)]
def choices(T:Quota)(i c d:ℕ):=
 T.supports.filter fun z=>decide (i+c+d≤z.1∧2*i+c+2*d≤z.2)
theorem choices_ok{T:Quota}{q:Shelf18}:
  q∈T.choices i c d↔q∈T.supports∧i+c+d≤q.1∧2*i+c+2*d≤q.2:=by
 simp only[choices,List.mem_filter,decide_eq_true_eq]
def bestRow(v:Shelf18→ℕ):List Shelf18→ Shelf18
 | []=>(0,0)
 | z :: zs=>
  let y:=bestRow v zs
  if zs=[]∨v z≤v y then z else y
theorem bestRow_mem(v:Shelf18→ℕ)(zs:List Shelf18)(hn:zs≠[]):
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
def slab(T:Quota)(i b c d:ℕ)(q:Shelf18):Line:=
 lane (T.W-4*i) (min T.H (q.2/2)-i) (min T.P q.1-i) (min T.R q.2-2*i) b c d
def rowcost(T:Quota)(i b c d:ℕ)(q:Shelf18):=
 (T.slab i b c d q).sum T.M (T.K-2*i-2*(b+c+d)) (T.count i b c d) i
def pick(T:Quota)(i b c d:ℕ):=
 bestRow (T.rowcost i b c d) (T.choices i c d)
def Ok(T:Quota)(i a b c d:ℕ):=
 i≤T.N∧i+a+b+c+d≤T.D∧4*i+b+2*c+3*d≤T.W∧i+d≤T.H ∧
 i+c+d≤T.P∧2*i+c+2*d≤T.R∧2*i+a+b+c+d+(b+c+d)≤T.K∧T.choices i c d≠[]
def price(T:Quota)(i a b c d:ℕ):=
 let q:=T.pick i b c d
 due i T.M (T.W-4*i) (min T.H (q.2/2)-i) (min T.P q.1-i) (min T.R q.2-2*i) (T.K-2*i) a b c d
theorem earlier18{S:Submodule k (Stream k)}{T:Quota}{q:Shelf18}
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
     kill (fun _ hx=>earlier18 h₀ sel ih hx) ?_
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
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The degree ceilings reserve the height needed for all earlier derivatives. -/
section PartP16MixRows
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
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
def ceiling(T:Quota)(i:ℕ):=T.M*178286-(T.depth-1)*46108-i*132178
def size(T:Quota)(i:ℕ):= ∑x∈T.tiles i,(T.ceiling i-132178*x.degree)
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
 ramp (T.ceiling i-(b+c+d)*132178) 132178 (T.count i b c d)
def cost(T:Quota)(i b c d:ℕ):=
 T.rowcost i b c d (T.pick i b c d)
theorem area_eq(T:Quota)(i:ℕ):
  rows (T.W-4*i) (T.H-i) (T.clipped i (T.area i))=T.size i:=by
 refine T.form i _ _ ?_
 intro b c d hw
 rw[area,ramp_eq (by decide)]
 refine sum_congr rfl fun a _=> ?_
 rw[deg_eq,←Nat.sub_add_eq]
 change T.ceiling i-((b+c+d)*132178+a*132178)=T.ceiling i-132178*(a+b+c+d)
 rw[show(b+c+d)*132178+a*132178=132178*(a+b+c+d) by ring]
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
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The degree ceilings reserve the height needed for all earlier derivatives. -/
section PartP16MixModel
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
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
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
abbrev Output(α:k) (m:ℕ):=Form k→Image α m
def record(α:k)(m:ℕ):Stream k →ₗ[k] Output α m:=
 LinearMap.pi fun y=>(project α m).comp (LinearMap.proj y)
def stamp(α:k)(m i:ℕ):Form k →ₗ[k] Output α m:=
 LinearMap.pi fun y=>(project α m).comp (LinearMap.mulLeft k (peak α y^i))
def keys(T:Quota):=(range (T.N+1)).sigma fun i=>
 (T.tiles i).sigma fun x=>range (T.charge i x)
theorem keys_card(T:Quota):T.keys.card= ∑i∈range (T.N+1),T.bill i:=by
 simp[keys,card_sigma,bill]
def col(α:k)(T:Quota)(j: ↥T.keys):=
 let x:=j.val.2.1
 record α T.M (atom α j.val.1 j.val.2.2 (x 0) (x 1) (x 2) (x 3))
def pool(α:k)(T:Quota):Submodule k (Output α T.M):=
 Submodule.span k (Set.range (col α T))
instance finite_pool:Module.Finite k (pool α T):=
 Module.Finite.span_of_finite _ (Set.finite_range _)
theorem bound(α:k)(T:Quota):
  finrank k (pool α T)≤ ∑i∈range (T.N+1),T.bill i:=by
 rw[pool,←keys_card,←Fintype.card_coe]
 refine(finrank_span_le_card _).trans ?_
 rw[Set.toFinset_card]
 exact Fintype.card_range_le _
theorem raw_tile(α:k)(h:ℕ)(ht:T.Ok i a b c d):
  stamp α T.M i ((unitJet α).raw h a b c d)∈pool α T:=by
 let S:=(pool α T).comap (record α T.M)
 have kill (x:Stream k) (hx:∀y,lineX α^T.M∣x y):x∈S:=by
  change record α T.M x∈pool α T
  have hz:record α T.M x=0:=by
   ext1 y
   exact project_zero.mpr (hx y)
  rw[hz]
  exact Submodule.zero_mem _
 have paid (j h a b c d:ℕ) (ok:T.Ok j a b c d) (hh:h<T.price j a b c d):
   atom α j h a b c d∈S:=by
  have hm:(⟨j,⟨vec a b c d,h⟩⟩:Σ _:ℕ,Σ _:Shape,ℕ)∈T.keys:=
   mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ok.1),
    mem_sigma.mpr ⟨tile.mpr ok,mem_range.mpr hh⟩⟩
  change record α T.M (atom α j h a b c d)∈Submodule.span k (Set.range (col α T))
  exact Submodule.subset_span (Set.mem_range.mpr ⟨⟨_,hm⟩,rfl⟩)
 exact reduce (h:=h) kill paid ht
theorem raw_times(α:k)(h:ℕ)(ht:T.Ok i a b c d)(P:Polynomial k):
  stamp α T.M i (cc P*(unitJet α).raw h a b c d)∈pool α T:=by
 induction P using Polynomial.induction_on generalizing h with
 | C x=>
  rw[←inner_smul,map_smul]
  exact Submodule.smul_mem _ _ (raw_tile α h ht)
 | add P Q ih ih'=>
  rw[map_add,add_mul,map_add]
  exact Submodule.add_mem _ (ih h) (ih' h)
 | monomial j x ih=>
  rw[pow_succ,←mul_assoc,map_mul cc]
  have he (Q:Form k):Q*cc Polynomial.X*(unitJet α).raw h a b c d =
    Q*(unitJet α).raw (h+1) a b c d+α•(Q*(unitJet α).raw h a b c d):=by
   rw[raw_succ,inner_smul,lineX,localX,map_sub]
   ring
  rw[he,map_add,map_smul]
  exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))
theorem shifted_times(α β:k)(ht:T.Ok i a b c d)(P:Polynomial k):
  stamp α T.M i (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
   pool α T:=by
 rw[add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
 refine Submodule.sum_mem _ fun j hj=> ?_
 have h₀:j≤a:=Nat.le_of_lt_succ (mem_range.mp hj)
 have h₁:T.Ok i j b c d:=by
  have hc₁:=ht.2.2.2.2.2.2.2
  unfold Ok at *
  refine⟨?_,?_,?_,?_,?_,?_,?_,hc₁⟩<;>omega
 have he:=raw_times α 0 h₁ (P*Polynomial.C β^(a-j)*(a.choose j:Polynomial k))
 rw[map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at he
 simp only[unitJet,Jet.raw,pow_zero,one_mul] at he
 convert he using 2
 ring
theorem mono_tile(α β:k)(hx:x∈T.tiles i)(P:Polynomial k):
  stamp α T.M i (tube α β (monomial x P))∈pool α T:=by
 rw[mono_eq]
 simp only[map_mul (tube α β),map_pow (tube α β),tube_C,tube_X,Matrix.cons_val]
 have ht:=shifted_times α β (tile.mp hx) (P*2^(x 2)*6^(x 3))
 rw[map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
 change stamp α T.M i (cc P*(cc (Polynomial.C β)+lead α)^(x 0)*xx 0^(x 1) *
  (-2*xx 1)^(x 2)*(6*xx 2)^(x 3))∈_
 rw[show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
 convert ht using 2
 ring
def tranche(k:Type)[Field k](T:Quota)(i:ℕ):=
 seriesSpace k (T.tiles i) (fun x=>T.ceiling i-132178*x.degree)
instance finite_tranche:Module.Finite k (tranche k T i):=space_finite
theorem collect_physical:
  tranche k T i≤physical k (T.D-i) (T.W-4*i) (T.H-i) 132178 (T.ceiling i):=by
 intro F hF
 apply series_mem.mpr
 intro x hx
 obtain⟨ha,hb⟩:=series_mem.mp hF x hx
 exact⟨(mem_filter.mp ha).1,hb⟩
theorem collected(α β:k)(hF:F∈tranche k T i):
  stamp α T.M i (tube α β F)∈pool α T:=by
 rw[F.as_sum,map_sum,map_sum]
 exact Submodule.sum_mem _ fun x hx=>mono_tile α β (series_mem.mp hF x hx).1 _
end Quota
end Aster71.Contact.Mix
end
end PartP16MixModel
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The degree ceilings reserve the height needed for all earlier derivatives. -/
section PartP16MixPick
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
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
variable{T:Quota}
abbrev Inputs(k:Type) [Field k] (T:Quota):=
 ∀i:Fin (T.N+1), ↥(tranche k T i.val)
theorem dimension(k:Type)[Field k](T:Quota):
  finrank k (Inputs k T)= ∑i∈range (T.N+1),T.size i:=by
 letI:∀i:Fin (T.N+1),Module.Free k ↥(tranche k T i.val):=
  fun i=>Module.Free.of_divisionRing k ↥(tranche k T i.val)
 letI:∀i:Fin (T.N+1),Module.Finite k ↥(tranche k T i.val):=fun _=>inferInstance
 unfold Inputs
 rw[Module.finrank_pi_fintype,←Fin.sum_univ_eq_sum_range T.size]
 exact sum_congr rfl fun _ _=>series_dim ..
def send(α β:k)(T:Quota):Inputs k T →ₗ[k] Output α T.M:=
 ∑i:Fin (T.N+1),(stamp α T.M i.val).comp ((transfer α β).comp
   ((tranche k T i.val).subtype.comp (LinearMap.proj i)))
theorem send_val(α β:k)(v:Inputs k T)(y:Form k):
  send α β T v y=project α T.M (∑i:Fin (T.N+1),
   (xx 3+lineX α*y)^i.val*tube α β (v i).val):=by
 rw[send,LinearMap.sum_apply,Finset.sum_apply,map_sum]
 exact sum_congr rfl fun _ _=>rfl
theorem sent(α β:k)(T:Quota):
  (⊤ : Submodule k (Inputs k T)).map (send α β T)≤pool α T:=by
 rintro _ ⟨v,_,rfl⟩
 rw[send,LinearMap.sum_apply]
 exact Submodule.sum_mem _ fun i _=>collected α β (v i).property
theorem sent_bound(α β:k)(T:Quota):
  finrank k ↥((⊤ : Submodule k (Inputs k T)).map (send α β T))≤ ∑i∈range (T.N+1),T.bill i:=
 (Submodule.finrank_mono (sent α β T)).trans (bound _ _)
theorem interpolate{ι:Type} [Fintype ι](pin msg:ι→k)
  (hn:Fintype.card ι=262144)
  (surplus:262144*(∑i∈range (T.N+1),T.bill i) < ∑i∈range (T.N+1),T.size i):
  ∃V:Fin (T.N+1)→Form k,(∀i:Fin (T.N+1),V i∈tranche k T i.val)∧(∃i,V i≠0) ∧
   ∀a (y:Form k),lineX (pin a)^T.M∣ ∑i:Fin (T.N+1),
    (xx 3+lineX (pin a)*y)^i.val*tube (pin a) (msg a) (V i):=by
 by_contra he
 have hk (v:Inputs k T) (_:v∈(⊤ : Submodule k (Inputs k T)))
   (hv:∀a,send (pin a) (msg a) T v=0):v∈(⊥ : Submodule k (Inputs k T)):=by
  refine(Submodule.mem_bot k).mpr ?_
  by_contra h₀
  apply he
  refine⟨fun i=>(v i).val,fun i=>(v i).property,?_,?_⟩
  · by_contra! h
    exact h₀ (funext fun i=>Subtype.ext (h i))
  intro a y
  have H:=congrFun (hv a) y
  rwa[send_val,Pi.zero_apply,project_zero] at H
 let:∀a:ι,Module k (Output (pin a) T.M):=
  fun a=>inferInstanceAs (Module k (Output (pin a) T.M))
 have H:=simultaneous (k:=k) (M:=Inputs k T) (V:=⊤) (W:=⊥) (I:=ι)
  (P:=fun a=>Output (pin a) T.M) (fun a=>send (pin a) (msg a) T) hk
 simp only[finrank_bot,Nat.add_zero,finrank_top,dimension] at H
 have ht:=H.trans (sum_le_sum (fun a _=>sent_bound (pin a) (msg a) T))
 rw[sum_const,card_univ,hn,smul_eq_mul] at ht
 exact surplus.not_ge ht
end Quota
end Aster71.Contact.Mix
end
end PartP16MixPick
end
section
/- Row aggregation follows the mixed interpolation code in MixTable18,
   adapted from espitau's Proximity Prize submission #1015. -/
set_option maxHeartbeats 6200000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Contact.Mix.Quota
open Finset Raw Census
def naE6:Quota:=⟨184,94,26,49,232,52,23,137,3⟩
def na0d:Quota:=⟨141,74,20,34,178,40,18,105,2⟩
def na11:Quota:=⟨97,50,14,25,122,28,8,72,1⟩
end Aster71.Contact.Mix.Quota
end
end
end
section
set_option maxHeartbeats 12500000
set_option maxRecDepth 32000
open Finset
noncomputable section
namespace Aster71.Contact.Mix.Quota.Fast
open Raw Census
local infixl:65 " +% " => Nat.add
local infixl:65 " -% " => Nat.sub
local infixl:70 " *% " => Nat.mul
local infixl:70 " /% " => Nat.div
def low(x y:ℕ):=x -% (x -% y)
def high(x y:ℕ):=y +% (x -% y)
def allowance(b c s e:ℕ):=
 low (low (low (3 *% s) (2 *% s +% e)) (low (s +% b +% c) (s +% b +% e)))
  (low ((6 *% s +% 3 *% b) /% 4) ((4 *% s +% 2 *% b +% e) /% 3))
def worth(x b c s e f t:ℕ):=
 let r:=low e f
 low (low (low (low (3 *% x) (2 *% x +% r)) (allowance b c s r))
  (low (low (x +% f +% r) (s +% f +% r)) ((2 *% s +% b +% f +% r) /% 2)))
  (low (x +% t) (low (s +% t) (s +% (b +% t) /% 2)))
def step(m s n:ℕ):=
 let j:=low n (m /% s +% 1)
 (2 *% j *% m -% j *% (j -% 1) *% s) /% 2
def west(m n r f u:ℕ):=
 let l:=low n (low r (u /% 3) +% 1)
 let h:=low n (high l (low f ((u -% r) /% 2) +% 1))
 let j:=low n (high h (u -% (f +% r) +% 1))
 step m 4 l +% step (m -% r -% 3 *% l) 3 (h -% l) +%
 step (m -% (f +% r) -% 2 *% h) 2 (j -% h) +% step (m -% u -% j) 1 (n -% j)
def east(m z n r f u:ℕ):=
 let l:=low n (low r (u /% 3) +% 1)
 let h:=low n (high l (low f ((u -% r) /% 2) +% 1))
 let j:=low n (high h (u -% (f +% r) +% 1))
 step (m -% z) 2 l +% step (m -% z -% r -% l) 1 (h -% l) +%
  (j -% h) *% (m -% z -% (f +% r)) +% step (m +% n -% 1 -% z -% u) 1 (n -% j)
def test(b c s e f t B u a g z:ℕ):Bool:=
 let q:=z -% 2 *% g
 let r:=a +% 2 *% z
 Nat.ble r B && Nat.ble q f && Nat.ble u (worth (low a (B -% r)) b c s e (f -% q) t)
def cut(b c s e f t B u a g:ℕ):ℕ→ℕ
 | 0=>0
 | j+1=>if test b c s e f t B u a g (j+1) then j+1 else cut b c s e f t B u a g j
def front(b c s e f t m B u g:ℕ):=
 if Nat.ble (5 *% g +% u) m then
  let a:=m -% (5 *% g +% u)
  a +% 1 +% cut b c s e f t B u a g (3 *% g)
 else 0
def bonus(b c s e f t m B n i:ℕ):=
 let u:=worth m b c s e f t
 loop (fun j=>
   let z:=front b c s e f t m B u (j +% 1)
   low n z +% (n -% high z ((3 *% B +% 5 *% (j +% 1) +% 1 -% m) /% 2))) i
def rate(b c s e f v m B n i:ℕ):=
 let x:=low n (B /% 2 +% 1)
 let y:=B +% 1 -% x
 let t:=low (2 *% v) (v +% low e c)
 let w:=low e f
 let r:=low w (low (f +% w) t /% 2)
 let j:=low (f +% w) t -% r
 let u:=low (low (allowance b c s w) (low (s +% f +% w) ((2 *% s +% b +% f +% w) /% 2)))
      (low (s +% t) (s +% (b +% t) /% 2))
 west m x r j u +% (east m B y r j u -% east m B (y -% (n -% x)) r j u) -%
  bonus b c s e f t m B n i
def radix:ℕ:=1000000000000000
def piece(T:Quota)(i d:ℕ):=
 let w:=T.W -% 4 *% i -% 3 *% d
 let s:=i +% d
 if Nat.ble d (T.H -% i) then
  loop (fun c=>
   if Nat.ble (s +% c) T.P && Nat.ble (2 *% s +% c) T.R then
    let l:=w -% 2 *% c
    loop (fun b=>
     let g:=s +% c +% b
     let n:=low (T.D +% 1 -% g) (T.K +% 1 -% 2 *% g)
     step (T.M *% 178286 -% (T.depth -% 1) *% 46108 -% g *% 132178) 132178 n +%
      radix *% rate b c (l -% b) (low T.H (T.R /% 2) -% s) (T.P -% (s +% c))
      (T.R -% (2 *% s +% c)) T.M (T.K -% 2 *% g)
      n i) (l +% 1)
   else 0) (w /% 2 +% 1)
 else 0
def layer(T:Quota)(i:ℕ):=loop (piece T i) ((T.W -% 4 *% i) /% 3 +% 1)
def total(T:Quota):=loop (layer T) (T.N +% 1)
def rowSpan(T:Quota):=T.W /% 3 +% 1
def entry(T:Quota)(j:ℕ):=
 let i:=j /% rowSpan T
 let d:=Nat.mod j (rowSpan T)
 if Nat.ble d ((T.W -% 4 *% i) /% 3) then piece T i d else 0
def run(T:Quota)(s n:ℕ):=loop (fun j=>entry T (s +% j)) n
end Aster71.Contact.Mix.Quota.Fast

set_option maxHeartbeats 4000000
set_option maxRecDepth 28000
noncomputable section
namespace Aster71.Contact.Mix.Quota.Fast.Sea19
local infixl:65 " +% " => Nat.add
local infixl:65 " -% " => Nat.sub
local infixl:70 " *% " => Nat.mul
local infixl:70 " /% " => Nat.div
variable {b c s e f t m B n i g u x y j : ℕ}

private theorem lowMin (x y : ℕ) : low x y = min x y := by
  change x-(x-y) = min x y
  omega
private theorem highMax (x y : ℕ) : high x y = max x y := by
  change y+(x-y) = max x y
  omega
private theorem ad (x y : ℕ) : x +% y = x+y := rfl
private theorem su (x y : ℕ) : x -% y = x-y := rfl
private theorem mu (x y : ℕ) : x *% y = x*y := rfl
private theorem di (x y : ℕ) : x /% y = x/y := rfl

private theorem monoWorth (hx : x ≤ y) (hf : f ≤ j) :
    worth x b c s e f t ≤ worth y b c s e j t := by
  simp only [worth,allowance,lowMin,ad,mu,di]
  gcongr

private theorem endpoint (hi : 5*i+u ≤ m) (hg : g ≤ i)
    (ht : test b c s e f t B u (m-(5*i+u)) i (3*i) = true) :
    test b c s e f t B u (m-(5*g+u)) g (3*g) = true := by
  simp only [test,Bool.and_eq_true,Nat.ble_eq,lowMin,ad,su,mu] at *
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := ht
  refine ⟨⟨by omega, by omega⟩,h₃.trans (monoWorth ?_ ?_)⟩ <;> omega

private theorem haveCut {a z : ℕ} (ht : test b c s e f t B u a g z = true) :
    cut b c s e f t B u a g z = z := by
  cases z with
  | zero => rfl
  | succ k => rw [cut,ite_eq_left ht]

private theorem haveFront (hi : 5*i+u ≤ m) (hg : g ≤ i)
    (ht : test b c s e f t B u (m-(5*i+u)) i (3*i) = true) :
    front b c s e f t m B u g = m-u+1-2*g := by
  have e₁ : 5*g+u ≤ m := by omega
  have e₂ := haveCut (endpoint hi hg ht)
  simp only [front,Nat.ble_eq,ad,su,mu,ite_eq_left e₁,e₂]
  omega

private theorem tally (hi : 5*i+u ≤ m)
    (ht : test b c s e f t B u (m-(5*i+u)) i (3*i) = true)
    (hl : m≤u+n+1) (hr : m+2*n≤3*B+6) {k:ℕ} (hk : k ≤ i) :
    loop (fun j =>
      let z := front b c s e f t m B u (j + 1)
      low n z + (n - high z ((3*B + 5*(j+1) + 1 - m) / 2))) k = k * (m-u-k) := by
  induction k with
  | zero => simp [loop]
  | succ k ih =>
    rw [loop,ih (by omega)]
    simp only [haveFront hi hk ht,lowMin,highMax]
    have he : m-u-k = m-u-(k+1)+1 := by omega
    rw [he,Nat.mul_add,Nat.mul_one,Nat.succ_mul k (m-u-(k+1))]
    omega

def seat (e f t u : ℕ) :=
 let w := low e f
 high (high ((u +% 2) /% 3) ((u -% w +% 1) /% 2))
      (high (u -% (f +% w)) (u -% t))

def minimumF (b s e u : ℕ) :=
 let h := high (u -% 2 *% s) (u -% (s +% b))
 let v := high ((u -% s +% 1) /% 2) (u -% (s +% e))
 let w := 2 *% u -% (2 *% s +% b)
 high (high (h) (3 *% u -% (4 *% s +% 2 *% b)))
   (high v (high ((w +% 1) /% 2) (w -% e)))

private theorem need {z : ℕ} (hf : z ≤ f)
    (ht : u ≤ worth x b c s e z t) :
    seat e f t u ≤ x ∧ minimumF b s e u ≤ z := by
  simp only [worth,allowance,lowMin,ad,mu,di,le_min_iff] at ht
  simp only [seat,minimumF,highMax,lowMin,ad,su,mu,di,max_le_iff]
  obtain ⟨⟨⟨⟨h₁,h₂⟩,⟨⟨⟨_,h₃⟩,⟨_,h₄⟩⟩,⟨_,h₅⟩⟩⟩,⟨⟨h₆,h₇⟩,h₈⟩⟩,h₉,_⟩ := ht
  repeat' first | constructor | omega

def upper (b s e f t B u a g:ℕ) :=
 let r:=seat e f t u
 if Nat.ble r a then
    low ((B -% a -% r) /% 2) (2 *% g +% f -% minimumF b s e u)
 else 0

private theorem bound {a z : ℕ}
    (ht : test b c s e f t B u a g z = true) : z ≤ upper b s e f t B u a g := by
  simp only [test,Bool.and_eq_true,Nat.ble_eq,lowMin,ad,su,mu] at ht
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := ht
  obtain ⟨h₄,h₅⟩:=need (Nat.sub_le f _) h₃
  have ha : seat e f t u ≤ a := le_trans h₄ (min_le_left ..)
  simp only [upper,Nat.ble_eq,ite_eq_left ha,lowMin,ad,su,mu,di]
  omega

private theorem smaller {a : ℕ} (j:ℕ) :
    cut b c s e f t B u a g (low j (upper b s e f t B u a g)) = cut b c s e f t B u a g j := by
  rw [lowMin]
  induction j with
  | zero => rw [min_eq_left (Nat.zero_le _)]
  | succ k ih =>
    by_cases h : k+1 ≤ upper b s e f t B u a g
    · rw [min_eq_left h]
    have e₁ : ¬ (test b c s e f t B u a g (k+1) = true) := fun he => h (bound he)
    rw [min_eq_right (by omega),cut,ite_eq_right e₁]
    rw [min_eq_right (by omega)] at ih
    exact ih

def first (b c s e f t m B u g:ℕ) :=
  if Nat.ble (5 *% g +% u) m then
    let a := m -% (5 *% g +% u)
    a +% 1 +% cut b c s e f t B u a g (low (3 *% g) (upper b s e f t B u a g))
  else 0

def extra (b c s e f t m B n i:ℕ) :=
 let u:=worth m b c s e f t
 loop (fun j=>
   let z:=first b c s e f t m B u (j +% 1)
   low n z +% (n -% high z ((3 *% B +% 5 *% (j +% 1) +% 1 -% m) /% 2))) i

theorem extra_eq(b c s e f t m B n i:ℕ) : extra b c s e f t m B n i = bonus b c s e f t m B n i := by
  simp only [extra,first,smaller,bonus,front]

def quick(b c s e f t m B n i:ℕ):=
 if Nat.beq i 0 then 0 else
 let u:=worth m b c s e f t
 if Nat.ble (5 *% i +% u) m && Nat.ble m (u +% n +% 1) &&
     Nat.ble (m +% 2 *% n) (3 *% B +% 6) && test b c s e f t B u (m -% (5 *% i +% u)) i (3 *% i)
 then i *% (m -% u -% i)
 else extra b c s e f t m B n i

theorem quick_eq(b c s e f t m B n i:ℕ):
    quick b c s e f t m B n i = bonus b c s e f t m B n i := by
  rw [quick]
  split
  · rename_i h
    have hx : i=0 := Nat.eq_of_beq_eq_true h
    subst i
    rfl
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true,Nat.ble_eq,ad,su,mu] at h
    obtain ⟨⟨⟨hm,hl⟩,hr⟩,ht⟩ := h
    exact (tally hm ht hl hr (le_refl _)).symm
  exact extra_eq ..

private theorem wedge (x r:ℕ) (h : x ≤ r) : step x 1 r = (x *% (x +% 1)) /% 2 := by
  rw [step]
  simp only [lowMin,ad,su,mu,di,Nat.div_one]
  by_cases he : x = r
  · subst r
    rw [min_eq_left (by omega)]
    cases x with
    | zero => rfl
    | succ n =>
      rw [show n.succ-1=n by omega]
      congr 1
      exact Nat.sub_eq_of_eq_add (by ring)
  · rw [min_eq_right (by omega),Nat.add_sub_cancel]
    congr 1
    exact Nat.sub_eq_of_eq_add (by ring)

private theorem noStep (x r:ℕ) : step 0 x r = 0 := by
  simp [step,di]
private theorem noLength (x r:ℕ) : step x r 0 = 0 := by
  simp [step,lowMin,di]

def right (m z n r f u:ℕ) :=
  if Nat.beq n 0 then 0 else if Nat.ble m z then
    let x := m +% n -% 1 -% z -% u
    (x *% (x +% 1)) /% 2
  else east m z n r f u

private theorem right_eq (m z n r f u:ℕ) : right m z n r f u = east m z n r f u := by
  rw [right]
  split
  · rename_i h
    have h' : n = 0 := Nat.eq_of_beq_eq_true h
    subst n
    simp [east,lowMin,noLength,di]
  split
  · rename_i h
    have he := Nat.ble_eq.mp h
    have z₀ : m-z = 0 := by omega
    simp only [east,ad,su,mu,di,z₀,Nat.zero_sub,noStep,Nat.mul_zero,Nat.zero_add]
    symm
    apply wedge
    simp only [lowMin,highMax]
    omega
  rfl

def force (n:ℕ) (f:ℕ→ℕ) : ℕ := Nat.casesOn n (f 0) fun i => f (Nat.succ i)
theorem force_eq (n:ℕ) (f:ℕ→ℕ) : force n f = f n := by cases n <;> rfl
def line(b c s e f v m B n i:ℕ):=
 let x:=low n (B /% 2 +% 1)
 let y:=B +% 1 -% x
 let t:=low (2 *% v) (v +% low e c)
 let w:=low e f
 let r:=low w (low (f +% w) t /% 2)
 let j:=low (f +% w) t -% r
 let u:=low (low (allowance b c s w) (low (s +% f +% w) ((2 *% s +% b +% f +% w) /% 2)))
      (low (s +% t) (s +% (b +% t) /% 2))
 west m x r j u +% (right m B y r j u -% right m B (y -% (n -% x)) r j u) -%
  quick b c s e f t m B n i

theorem line_eq(b c s e f v m B n i:ℕ) :
    line b c s e f v m B n i = rate b c s e f v m B n i := by
  simp only [line,right_eq,quick_eq,rate]

def cell(T:Quota)(i d:ℕ):=
 let w:=T.W -% 4 *% i -% 3 *% d
 let s:=i +% d
 if Nat.ble d (T.H -% i) then
  loop (fun c=>
   if Nat.ble (s +% c) T.P && Nat.ble (2 *% s +% c) T.R then
    let l:=w -% 2 *% c
    loop (fun b=>
     force (s +% c +% b) fun g =>
     let n:=low (T.D +% 1 -% g) (T.K +% 1 -% 2 *% g)
     step (T.M *% 178286 -% (T.depth -% 1) *% 46108 -% g *% 132178) 132178 n +%
      radix *% line b c (l -% b) (low T.H (T.R /% 2) -% s) (T.P -% (s +% c))
      (T.R -% (2 *% s +% c)) T.M (T.K -% 2 *% g)
      n i) (l +% 1)
   else 0) (w /% 2 +% 1)
 else 0

theorem cell_eq(T:Quota)(i d:ℕ) : cell T i d = piece T i d := by
  simp only [cell,force_eq,line_eq,piece]

def readCell(T:Quota)(j:ℕ):=
 let i:=j /% rowSpan T
 let d:=Nat.mod j (rowSpan T)
 if Nat.ble d ((T.W -% 4 *% i) /% 3) then cell T i d else 0

def applyRow(T:Quota)(s n:ℕ):=loop (fun j=>readCell T (s +% j)) n

theorem exactRow {T:Quota} {s n x:ℕ} (h : applyRow T s n = x) : run T s n = x := by
  have e : applyRow T s n = run T s n := by
    simp only [applyRow,readCell,cell_eq,run,entry]
  exact e.symm.trans h

end Aster71.Contact.Mix.Quota.Fast.Sea19
end
end
end
