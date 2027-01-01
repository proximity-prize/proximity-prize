import ProximityPrize.SubmissionLower.BevelSpan
import ProximityPrize.SubmissionLower.BevelPile
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option linter.all false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.DoubleCut
set_option backward.isDefEq.respectTransparency false
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
def shadowC(H:Form k)(α β:k)(a w z q₀ m:ℕ):Submodule k (Image α m):=
 (cell k a w z q₀).map ((channel α β m).comp (LinearMap.mulLeft k H))
def modTestC(H:Form k)(α β:k)(a w z q₀ m:ℕ):=
 (shadowC H α β a w z q₀ m).mkQ.comp (channel α β m)
theorem shadow_leC(hb:H∈cell k b u 2 r₀)(ha:b≤a)(hw:u≤w)(hz:2≤z)(hr:r₀≤q₀):
  shadowC H α β (a-b) (w-u) (z-2) (q₀-r₀) m≤area α β a w z q₀ m:=by
 rintro _ ⟨F,hF,rfl⟩
 refine⟨H*F,?_,rfl⟩
 have hg:=product hb hF
 rwa[Nat.add_sub_of_le ha,Nat.add_sub_of_le hw,Nat.add_sub_of_le hz,Nat.add_sub_of_le hr] at hg
theorem modTest_zeroC:modTestC H α β a w z q₀ m F=0↔
  ∃G∈cell k a w z q₀,lineX α^m∣tube α β (F-H*G):=by
 rw[modTestC,LinearMap.comp_apply,←LinearMap.mem_ker,Submodule.ker_mkQ]
 constructor
 · rintro ⟨G,hG,he⟩
   refine⟨G,hG,?_⟩
   rw[←channel_zero,map_sub,sub_eq_zero]
   exact he.symm
 rintro ⟨G,hG,he⟩
 rw[←channel_zero,map_sub,sub_eq_zero] at he
 exact⟨G,hG,he.symm⟩
theorem shadow_dimC(hp:Precision α β H j)(a w z q₀ m:ℕ):
  finrank k (shadowC H α β a w z q₀ m)=finrank k (area α β a w z q₀ (m-j)):=by
 apply same_rank
 intro F
 change channel α β m (H*F)=0↔channel α β (m-j) F=0
 rw[channel_zero,channel_zero,hp.cancel]
theorem modTest_boundC[CharP k 2130706433](hb:H∈cell k b u 2 r₀)(ha:b≤a)
  (hw:u≤w)(hz:2≤z)(hr:r₀≤q₀)(hp:Precision α β H j)(hB:BalancedC (a-b) (w-u) (z-2) (q₀-r₀) n)(hm:m-j≤n)
  (P:Submodule k (Form k))(hP:P≤cell k a w z q₀):
  finrank k (P.map (modTestC H α β (a-b) (w-u) (z-2) (q₀-r₀) m))+amount (a-b) (w-u) (z-2) (q₀-r₀) (m-j)
   ≤ amount a w z q₀ m:=by
 let f:=channel α β m
 let V:=shadowC H α β (a-b) (w-u) (z-2) (q₀-r₀) m
 have hl:V≤(cell k a w z q₀).map f:=shadow_leC hb ha hw hz hr
 have h₁:Module.Finite k ((cell k a w z q₀).map f):=area_finite
 have hg:=cut_domain _ f _ hl
 rw[show finrank k V=amount (a-b) (w-u) (z-2) (q₀-r₀) (m-j) from
  (shadow_dimC hp _ _ _ _ m).trans (hB.rank hm α β)] at hg
 have h₂:Module.Finite k ((cell k a w z q₀).map (V.mkQ.comp f)):=by
  rw[Submodule.map_comp]
  infer_instance
 change finrank k (P.map (V.mkQ.comp f))+_≤_
 refine(Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hP)) _).trans ?_
 exact hg.le.trans (area_bound ..)
end Aster71.DoubleCut
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section DoubleReserve
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
def stock(k:Type)[Field k](a w l q₀ d n:ℕ):=
 seriesSpace k (Hinge.pool a w l q₀) (fun x=>n-d*x.degree)
instance stock_finite:Module.Finite k (stock k a w l q₀ d n):=space_finite
theorem stock_dim(k:Type)[Field k](a w l q₀ d n:ℕ):
  finrank k (stock k a w l q₀ d n)=Hinge.space a w l q₀ d n:=series_dim ..
theorem stock_mem:F∈stock k a w l q₀ d n↔
  ∀x∈F.support,x∈Hinge.pool a w l q₀∧(F.coeff x).natDegree+d*x.degree<n:=by
 rw[stock,series_mem]
 exact forall_congr' fun x=>forall_congr' fun _=>and_congr_right' (by omega)
theorem stock_le:stock k a w l q₀ d n≤cell k a w l q₀:=
 fun _ hF=>member.mpr fun x hx=>(stock_mem.mp hF x hx).1
theorem stock_iff(hn:0<n):
  F∈stock k a w z q₀ d n↔F∈cell k a w z q₀∧altitude d F<n:=by
 constructor
 · intro h
   refine⟨stock_le h,?_⟩
   have he:altitude d F≤n-1:=by
    refine altitude_iff.mpr fun x hx=> ?_
    have:=(stock_mem.mp h x hx).2
    omega
   omega
 rintro ⟨h₁,h₂⟩
 exact stock_mem.mpr fun x hx=>⟨member.mp h₁ x hx,(ceiling d F x hx).trans_lt h₂⟩
variable{ι:Type}{pin msg:ι→k}
variable{μ:ι→ℕ}
structure MeterC(b u a w z q₀ r₀ m e δ:ℕ):Prop where
 size:b≤a
 width:u≤w
 cap:2≤z
 joint:r₀≤q₀
 high:∃n,m≤n∧BalancedC (a-b) (w-u) (z-2) (q₀-r₀) n
 localFee:∀j≤b+u,
  amount a w z q₀ (m-e*j)≤δ+amount (a-b) (w-u) (z-2) (q₀-r₀) (m-(e+1)*j)
variable{δ:ℕ}
theorem MeterC.fee[CharP k 2130706433](h:MeterC H.totalDegree (Raw.index H) a w z q₀ r₀ m e δ)
  (hh:H∈cell k H.totalDegree (Raw.index H) 2 r₀)(hH:Atom R H)(hp:Precision α β H j)(d n:ℕ):
  finrank k ((stock k a w z q₀ d n).map
   (modTestC H α β (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀) (m-e*j)))≤δ:=by
 obtain⟨t,ht,hb⟩:=h.high
 have hh:=modTest_boundC (H:=H) hh
  h.size h.width h.cap h.joint hp hb (show m-e*j-j≤t by omega)
  (stock k a w z q₀ d n) stock_le
 have hl:=h.localFee j (contact_bound hH hp.divides)
 rw[Nat.succ_mul,←Nat.sub_sub] at hl
 exact Nat.le_of_add_le_add_right (hh.trans hl)
section
def reserveC(pin msg:ι→k)(μ:ι→ℕ)(H:Form k)(a w z q₀ d n:ℕ):Submodule k (Form k) where
 carrier:={F | F∈stock k a w z q₀ d n∧congruent pin msg μ H F}
 zero_mem':=⟨zero_mem _,fun _=>⟨0,by rw[mul_zero,sub_zero,map_zero];exact dvd_zero _⟩⟩
 add_mem':=by
  rintro F G ⟨hF,h₁⟩ ⟨hG,h₂⟩
  refine⟨Submodule.add_mem _ hF hG,fun i=> ?_⟩
  obtain⟨F',hf⟩:=h₁ i
  obtain⟨G',hg⟩:=h₂ i
  use F'+G'
  rw[mul_add,add_sub_add_comm,map_add]
  exact dvd_add hf hg
 smul_mem':=by
  rintro c F ⟨hF,hh⟩
  refine⟨Submodule.smul_mem _ _ hF,fun i=> ?_⟩
  obtain⟨G,hg⟩:=hh i
  use c•G
  rw[mul_smul_comm,←smul_sub,AlgHom.map_smul_of_tower,Algebra.smul_def]
  exact dvd_mul_of_dvd_right hg _
theorem in_reserveC:F∈reserveC pin msg μ H a w z q₀ d n↔
  F∈stock k a w z q₀ d n∧congruent pin msg μ H F:=Iff.rfl
theorem reserve_leC:reserveC pin msg μ H a w z q₀ d n≤ stock k a w z q₀ d n:=
 fun _ hf=>hf.1
instance finite_reserveC:Module.Finite k (reserveC pin msg μ H a w z q₀ d n):=
 Submodule.finiteDimensional_of_le reserve_leC
variable[Fintype ι]
theorem reserve_boundC[CharP k 2130706433](h:MeterC H.totalDegree (Raw.index H) a w z q₀ r₀ m e δ)
  (hh:H∈cell k H.totalDegree (Raw.index H) 2 r₀)(hH:Raw.Atom R H)(hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)(d n:ℕ):
  Hinge.space a w z q₀ d n≤262144*δ+finrank k (reserveC pin msg (fun i=>m-e*μ i) H a w z q₀ d n):=by
 let f (i:ι):=modTestC H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀) (m-e*μ i)
 let T (i:ι):=Image (pin i) (m-e*μ i) ⧸ shadowC H (pin i) (msg i)
  (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀) (m-e*μ i)
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=simultaneous (V:=stock k a w z q₀ d n)
  (W:=reserveC pin msg (fun i=>m-e*μ i) H a w z q₀ d n) (P:=T) f (by
   intro F hF hh
   refine in_reserveC.mpr ⟨hF,fun i=> ?_⟩
   obtain⟨G,_,hg⟩:=modTest_zeroC.mp (hh i)
   exact⟨G,hg⟩)
 rw[stock_dim] at ht
 refine ht.trans (Nat.add_le_add_right ?_ _)
 rw[←hc,←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>h.fee hh hH (hp i) d n
end
end Aster71.DoubleCut
end
end
end DoubleReserve
section DoublePile
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def count(a w z q₀:ℕ):=(Hinge.pool a w z q₀).card
def shelf(k:Type)[Field k](l a w z q₀:ℕ):=Banner.palette l (cell k a w z q₀)
def stack(k:Type)[Field k](l a w z q₀ h:ℕ):=Banner.palette l (stock k a w z q₀ 0 h)
theorem in_shelf:P∈shelf k l a w z q₀↔P.natDegree≤l∧ ∀i,P.coeff i∈cell k a w z q₀:=
 mem_palette
theorem in_stack:P∈stack k l a w z q₀ h↔P.natDegree≤l∧ ∀i,P.coeff i∈stock k a w z q₀ 0 h:=
 mem_palette
theorem stack_le:stack k l a w z q₀ h≤ shelf k l a w z q₀:=palette_mono le_rfl stock_le
theorem stock_full:stock k a w z q₀ d n≤physical k a w w d n:=fun _ hf=>relax hf
theorem stack_full:stack k l a w z q₀ h≤ slab k l a w h:=palette_mono le_rfl stock_full
theorem shelf_full:shelf k l a w z q₀≤rack k l a w:=
 palette_mono le_rfl (fun _ hf=>(Clipped.caps.mp (caps.mp hf).1).1)
instance finite_stack:Module.Finite k (stack k l a w z q₀ h):=
 Submodule.finiteDimensional_of_le stack_full
theorem stack_dim(k:Type)[Field k](l a w z q₀ h:ℕ):
  finrank k (stack k l a w z q₀ h)=(l+1)*(h*count a w z q₀):=by
 rw[stack,palette_dim,stock_dim,Hinge.space]
 simp[count,smul_eq_mul,mul_comm]
theorem cell_mono(ha:a≤b):cell k a w z q₀≤cell k b w z q₀:=by
 intro F hF
 exact caps.mpr ⟨box_mono ha le_rfl le_rfl (caps.mp hF).1,(caps.mp hF).2⟩
theorem shelf_product(hF:F∈cell k b u r r₀)(hP:P∈shelf k l a w z q₀):
  LC F*P∈shelf k l (b+a) (u+w) (r+z) (r₀+q₀):=by
 obtain⟨hd,h⟩:=in_shelf.mp hP
 refine in_shelf.mpr ⟨(Polynomial.natDegree_C_mul_le ..).trans hd,fun i=> ?_⟩
 rw[Polynomial.coeff_C_mul]
 exact product hF (h i)
theorem shelf_const(D:Polynomial k)(hP:P∈shelf k l a w z q₀):
  LC (cc D)*P∈shelf k l a w z q₀:=by
 have hc:cc D∈cell k 0 0 0 0:=caps.mpr ⟨const_box D,WeightCap.const _⟩
 simpa only[zero_add] using shelf_product hc hP
theorem thin(hh:0<h):
  F∈stock k a w z q₀ 0 h↔F∈cell k a w z q₀∧ ∀x,(F.coeff x).natDegree<h:=by
 constructor
 · intro hF
   refine⟨stock_le hF,fun x=> ?_⟩
   by_cases hx:x∈F.support
   · simpa only[zero_mul,add_zero] using (stock_mem.mp hF _ hx).2
   rw[MvPolynomial.notMem_support_iff.mp hx,Polynomial.natDegree_zero]
   exact hh
 rintro ⟨hF,hg⟩
 exact stock_mem.mpr fun x hx=>⟨member.mp hF x hx,by simpa using hg x⟩
theorem paint(f:Polynomial k→ Polynomial k)(hf:f 0=0)
  (hF:F∈cell k a w z q₀):repaint f F∈cell k a w z q₀:=by
 refine member.mpr fun x hx=>member.mp hF x ?_
 by_contra he
 exact mem_support_iff.mp hx (by rw[repaint_coeff f hf,notMem_support_iff.mp he,hf])
theorem divide_cell(hD:0<D.natDegree)(hF:F∈cell k a w z q₀):
  ∃G∈stock k a w z q₀ 0 D.natDegree,∃R∈cell k a w z q₀,F=G+cc D*R:=by
 have hd:(0:Polynomial k)%D=0:=by simp
 have hq:(0:Polynomial k)/D=0:=by simp
 refine⟨repaint (· % D) F,(thin hD).mpr ⟨paint _ hd hF,fun x=> ?_⟩,
  repaint (· / D) F,paint _ hq hF,?_⟩
 · rw[repaint_coeff _ hd]
   exact Polynomial.natDegree_mod_lt _ hD.ne'
 ext x:1
 rw[AddMonoidAlgebra.coeff_add,Finsupp.add_apply,MvPolynomial.coeff_C_mul,repaint_coeff _ hd,repaint_coeff _ hq]
 exact(EuclideanDomain.mod_add_div _ _).symm
theorem divide_shelf(hD:0<D.natDegree)(hP:P∈shelf k l a w z q₀):
  ∃Q∈stack k l a w z q₀ D.natDegree,∃S∈shelf k l a w z q₀,P=Q+LC (cc D)*S:=by
 obtain⟨hd,h⟩:=in_shelf.mp hP
 have hp (i:Fin (l+1)):=divide_cell hD (h i.val)
 choose G hG R hR he using hp
 let v (i:Fin (l+1)):stock k a w z q₀ 0 D.natDegree:=⟨G i,hG i⟩
 let rows₀ (i:Fin (l+1)):cell k a w z q₀:=⟨R i,hR i⟩
 refine⟨collect l _ v,⟨v,rfl⟩,collect l _ rows₀,⟨rows₀,rfl⟩,?_⟩
 apply Polynomial.ext
 intro i
 rw[Polynomial.coeff_add,Polynomial.coeff_C_mul]
 rcases lt_or_ge i (l+1) with hi|hi
 · rw[collect_low v hi,collect_low rows₀ hi]
   exact he ⟨i,hi⟩
 rw[collect_high v hi,collect_high rows₀ hi,mul_zero,add_zero]
 exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
end Aster71.DoubleCut
end
end
end DoublePile
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section DoubleTangent
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem first_var:xx 0∈cell k 1 0 0 0:=by
 refine member.mpr fun x hx=> ?_
 rw[MvPolynomial.support_X,mem_singleton] at hx
 subst x
 rw[Hinge.inside,ord_eq,deg_eq]
 simp[Finsupp.single_apply]
theorem raise_cell(hh:0<h)(hF:F∈stock k a w z q₀ 0 h):
  xx 0*F∈stock k (a+1) w z q₀ 0 h:=by
 obtain⟨hb,hf⟩:=(thin hh).mp hF
 refine(thin hh).mpr ⟨?_,?_⟩
 · simpa only[zero_add,add_comm 1] using product first_var hb
 rw[mul_comm]
 exact Light.mul_var hh hf _
theorem drop_cell(hh:0<h)(hF:xx 0*F∈stock k a w z q₀ 0 h):
  F∈stock k (a-1) w z q₀ 0 h∧(a=0→F=0):=by
 have ht:=Banner.drop_column hh (stock_full hF)
 refine⟨stock_mem.mpr fun x hx=> ?_,ht.2⟩
 have hz:Finsupp.single (0:Coord) 1+x∈(xx 0*F).support:=by
  rw[MvPolynomial.mem_support_iff,MvPolynomial.coeff_X_mul]
  exact MvPolynomial.mem_support_iff.mp hx
 have he:=(stock_mem.mp hF _ hz).1
 rw[Hinge.inside] at he
 have hx':=(phys_mem.mp ht.1 x hx)
 have hy:=entry.mp hx'.1
 simp only[Finsupp.add_apply,Finsupp.single_apply] at he
 norm_num at he
 exact⟨Hinge.inside.mpr ⟨hy.1,hy.2.1,by omega,by omega⟩,hx'.2⟩
theorem stock_mono(ha:a≤b):stock k a w z q₀ 0 h≤ stock k b w z q₀ 0 h:=by
 intro F hF
 refine stock_mem.mpr fun x hx=>⟨?_,(stock_mem.mp hF x hx).2⟩
 exact member.mp (cell_mono ha (stock_le hF)) x hx
theorem raise_one(hh:0<h)(hP:P∈stack k l a w z q₀ h):
  tangent k*P∈stack k (l+1) (a+1) w z q₀ h:=by
 obtain⟨hd,hc⟩:=in_stack.mp hP
 refine in_stack.mpr ⟨Polynomial.natDegree_mul_le.trans ?_,fun i=> ?_⟩
 · rw[tangent_degree]
   omega
 rw[tangent_coeff]
 refine Submodule.sub_mem _ ?_ (raise_cell hh (hc i))
 cases i with
 | zero=>rw[Polynomial.coeff_X_mul_zero];exact Submodule.zero_mem _
 | succ i=>rw[Polynomial.coeff_X_mul];exact stock_mono (by omega) (hc i)
theorem drop_coeff(hh:0<h)(hP:tangent k*P∈stack k l a w z q₀ h)(i:ℕ):
  P.coeff i∈stock k (a-1) w z q₀ 0 h∧(a=0→ P.coeff i=0):=by
 induction i with
 | zero=>
  apply drop_cell hh
  have he:=(in_stack.mp hP).2 0
  rw[tangent_coeff,Polynomial.coeff_X_mul_zero,zero_sub] at he
  exact(Submodule.neg_mem_iff _).mp he
 | succ i ih=>
  apply drop_cell hh
  have he:=(in_stack.mp hP).2 (i+1)
  rw[tangent_coeff,Polynomial.coeff_X_mul] at he
  exact(Submodule.sub_mem_iff_right _ (stock_mono (Nat.sub_le _ _) ih.1)).mp he
theorem drop_one(hh:0<h)(hP:tangent k*P∈stack k l a w z q₀ h):
  P∈stack k (l-1) (a-1) w z q₀ h∧(a=0→ P=0):=by
 refine⟨in_stack.mpr ⟨?_,fun i=>(drop_coeff hh hP i).1⟩,fun ha=> ?_⟩
 · by_cases he:P=0
   · rw[he,Polynomial.natDegree_zero];omega
   have hd:=(in_stack.mp hP).1
   rw[Polynomial.natDegree_mul (tangent_ne _) he,tangent_degree] at hd
   omega
 apply Polynomial.ext
 intro i
 rw[Polynomial.coeff_zero]
 exact(drop_coeff hh hP i).2 ha
theorem raise_many(hh:0<h)(hP:P∈stack k l a w z q₀ h)(b:ℕ):
  tangent k^b*P∈stack k (l+b) (a+b) w z q₀ h:=by
 induction b with
 | zero=>simpa only[pow_zero,one_mul,add_zero] using hP
 | succ b ih=>
  rw[pow_succ',mul_assoc]
  exact raise_one hh ih
theorem drop_many(hh:0<h)(hP:tangent k^b*P∈stack k l a w z q₀ h):
  P∈stack k (l-b) (a-b) w z q₀ h∧(a<b→ P=0):=by
 induction b generalizing l a with
 | zero=>
  rw[pow_zero,one_mul] at hP
  exact⟨hP,by omega⟩
 | succ b ih=>
  rw[pow_succ',mul_assoc] at hP
  obtain⟨hq,he⟩:=drop_one hh hP
  obtain⟨hs,hz⟩:=ih hq
  rw[Nat.sub_sub,Nat.sub_sub,add_comm 1] at hs
  refine⟨hs,fun ha=> ?_⟩
  by_cases h₀:a=0
  · exact(mul_eq_zero.mp (he h₀)).resolve_left (pow_ne_zero _ (tangent_ne k))
  exact hz (by omega)
def remainderCell(k:Type)[Field k](l a w z q₀ h b:ℕ):=
 if b≤a then stack k (l-b) (a-b) w z q₀ h else ⊥
theorem remainder_eq(hD:0<D.natDegree)(hl:b≤l)(a w z q₀:ℕ):
  stack k l a w z q₀ D.natDegree⊓atPole D b =
   (remainderCell k l a w z q₀ D.natDegree b).map (LinearMap.mulLeft k (tangent k^b)):=by
 apply le_antisymm
 · intro P hP
   obtain⟨hp,he⟩:=Submodule.mem_inf.mp hP
   obtain⟨Q,rfl⟩:=(residue_pole hD (stack_full hp)).mp he
   refine⟨Q,?_,rfl⟩
   obtain⟨hq,hz⟩:=drop_many hD hp
   rw[remainderCell]
   split
   · exact hq
   change Q=0
   exact hz (by omega)
 rintro _ ⟨P,hP,rfl⟩
 change tangent k^b*P∈_
 refine Submodule.mem_inf.mpr ⟨?_,tangent_mem D b P⟩
 rw[remainderCell] at hP
 split at hP
 · rename_i ha
   have hh:=raise_many hD hP b
   rwa[Nat.sub_add_cancel hl,Nat.sub_add_cancel ha] at hh
 change P=0 at hP
 rw[hP,mul_zero]
 exact Submodule.zero_mem _
end Aster71.DoubleCut
end
end
end DoubleTangent
section DoubleDepth
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def poleImg(D:Polynomial k)(l a w z q₀ b:ℕ):=
 (shelf k l a w z q₀).map (testPole D b)
def topImg(D:Polynomial k)(l a w z q₀ b:ℕ):=
 (stack k l a w z q₀ D.natDegree).map (testPole D b)
def endImg(D:Polynomial k)(l a w z q₀ b:ℕ):=
 (shelf k l a w z q₀).map (liftPole D b)
theorem decompose(hD:0<D.natDegree)(l a w z q₀ b:ℕ):
  poleImg D l a w z q₀ b=topImg D l a w z q₀ b⊔endImg D l a w z q₀ b:=by
 apply le_antisymm
 · rintro _ ⟨P,hP,rfl⟩
   obtain⟨Q,hQ,S,hS,rfl⟩:=divide_shelf hD hP
   rw[map_add]
   exact Submodule.add_mem_sup ⟨Q,hQ,rfl⟩ ⟨S,hS,rfl⟩
 refine sup_le (Submodule.map_mono stack_le) ?_
 rintro _ ⟨P,hP,rfl⟩
 exact⟨_,shelf_const D hP,rfl⟩
theorem disjoint(hD:0<D.natDegree)(l a w z q₀ b:ℕ):
  Disjoint (topImg D l a w z q₀ b) (endImg D l a w z q₀ b):=by
 rw[Submodule.disjoint_def]
 rintro _ ⟨P,hP,rfl⟩ ⟨Q,_,he⟩
 rw[lift_apply] at he
 rw[pole_eq_zero]
 apply pole_separate (Q:=Q) hD (stack_full hP)
 rw[←pole_eq_zero,map_sub,he,sub_self]
instance top_finite:Module.Finite k (topImg D l a w z q₀ b):=by
 unfold topImg
 infer_instance
def deficit(l a w z q₀ b:ℕ):=
 if b≤a then (l-b+1)*count (a-b) w z q₀ else 0
theorem end_finite(hn:D≠0)(ih:Module.Finite k (poleImg D l a w z q₀ b)):
  Module.Finite k (endImg D l a w z q₀ (b+1)):=by
 have hs:= @shift_finite k _ (Labels k) _ _ (shelf k l a w z q₀) (atPole D (b+1)) (atPole D b)
 have hh:=hs (LinearMap.mulLeft k (LC (cc D)))
 have hp:=hh (fun x=>pole_shift (b:=b) (P:=x) hn)
 have ht:=hp ih
 exact ht
theorem end_rank(hn:D≠0)(l a w z q₀ b:ℕ):
  finrank k (endImg D l a w z q₀ (b+1))=finrank k (poleImg D l a w z q₀ b):=by
 have hs:= @shift_rank k _ (Labels k) _ _ (shelf k l a w z q₀) (atPole D (b+1)) (atPole D b)
 have hh:=hs (LinearMap.mulLeft k (LC (cc D)))
 have hp:=hh (fun x=>pole_shift (b:=b) (P:=x) hn)
 exact hp
theorem base_rank(D:Polynomial k)(l a w z q₀:ℕ):poleImg D l a w z q₀ 0=⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨P,hP,rfl⟩
 rw[Submodule.mem_bot,pole_eq_zero,pole_zero]
 exact Submodule.mem_top
theorem all_finite(hD:0<D.natDegree)(l a w z q₀ b:ℕ):
  Module.Finite k (poleImg D l a w z q₀ b):=by
 induction b with
 | zero=>rw[base_rank];infer_instance
 | succ b ih=>
  have hn:D≠0:=Polynomial.ne_zero_of_natDegree_gt hD
  have ht:Module.Finite k (endImg D l a w z q₀ (b+1)):=
   end_finite hn ih
  rw[decompose hD]
  exact finite_sup (topImg D l a w z q₀ (b+1)) (endImg D l a w z q₀ (b+1)) top_finite ht
theorem rank_step(hD:0<D.natDegree)(l a w z q₀ b:ℕ):
  finrank k (poleImg D l a w z q₀ (b+1))=
   finrank k (topImg D l a w z q₀ (b+1))+finrank k (poleImg D l a w z q₀ b):=by
 have hn:=Polynomial.ne_zero_of_natDegree_gt hD
 have hi:=all_finite hD l a w z q₀ b
 have ht:Module.Finite k (endImg D l a w z q₀ (b+1)):=
  end_finite hn hi
 rw[decompose hD]
 have he:= @add_dim k _ _ _ _ (topImg D l a w z q₀ (b+1)) (endImg D l a w z q₀ (b+1))
  top_finite ht (disjoint hD l a w z q₀ (b+1))
 rw[he]
 exact congrArg (finrank k (topImg D l a w z q₀ (b+1)) + ·) (end_rank hn l a w z q₀ b)
theorem top_rank(hD:0<D.natDegree)(hl:b≤l)(a w z q₀:ℕ):
  finrank k (topImg D l a w z q₀ b)+D.natDegree*deficit l a w z q₀ b =
   D.natDegree*((l+1)*count a w z q₀):=by
 have hr:=image_kernel (M:=Labels k) (stack k l a w z q₀ D.natDegree) (atPole D b)
 have hh:Function.Injective (LinearMap.mulLeft k (tangent k^b)):=
  fun _ _ h=>mul_left_cancel₀ (pow_ne_zero _ (tangent_ne k)) h
 rw[remainder_eq hD hl,inj_map_dim (k:=k) (M:=Labels k) (N:=Labels k) (remainderCell k l a w z q₀ D.natDegree b) (f:=LinearMap.mulLeft k (tangent k^b)) hh,stack_dim] at hr
 change finrank k (topImg D l a w z q₀ b)+finrank k (remainderCell k l a w z q₀ D.natDegree b)=_ at hr
 rw[mul_left_comm D.natDegree,←hr]
 apply congrArg (Nat.add _)
 rw[deficit,remainderCell]
 by_cases hh:b≤a
 · rw[ite_eq_left hh,ite_eq_left hh,stack_dim];ring
 rw[ite_eq_right hh,ite_eq_right hh,mul_zero,finrank_bot]
theorem rank_depth(hD:0<D.natDegree)(hb:b≤l)(a w z q₀:ℕ):
  finrank k (poleImg D l a w z q₀ b)+D.natDegree*(∑j∈range b,deficit l a w z q₀ (j+1))=
   D.natDegree*(b*((l+1)*count a w z q₀)):=by
 induction b with
 | zero=>rw[base_rank,finrank_bot,sum_range_zero,zero_mul,mul_zero,zero_add]
 | succ b ih=>
  rw[rank_step hD,sum_range_succ,mul_add,add_comm (D.natDegree*_),add_add_add_comm,
   top_rank hD hb,ih (by omega)]
  ring
end Aster71.DoubleCut
end
end
end DoubleDepth
section DoubleExact
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def degree(a w z p:ℕ):= ∑x∈Hinge.pool a w z p,x.degree
def depth(a w z p:ℕ):= ∑x∈Hinge.pool a w z p,(x 1+x 2+x 3)
def poles(a w z p:ℕ):= ∑x∈Hinge.pool a w z p,(x 0+1).choose 2
def raise0(v:ℕ)(x:Shape):Shape:=vec (x 0+v) (x 1) (x 2) (x 3)
def drop0(v:ℕ)(x:Shape):Shape:=vec (x 0-v) (x 1) (x 2) (x 3)
theorem grow(v:ℕ)(x:Shape):drop0 v (raise0 v x)=x:=by
 ext i;fin_cases i
 · exact Nat.add_sub_cancel _ _
 all_goals rfl
theorem shrink(h:v≤x 0):raise0 v (drop0 v x)=x:=by
 ext i;fin_cases i
 · exact Nat.sub_add_cancel h
 all_goals rfl
theorem add_cap(x:Shape)(v a w z p:ℕ):
  raise0 v x∈Hinge.pool (a+v) w z p↔x∈Hinge.pool a w z p:=by
 rw[Hinge.inside,Hinge.inside,ord_eq,deg_eq,ord_eq x,deg_eq x]
 change (x 0+v+x 1+x 2+x 3≤a+v∧x 1+2*x 2+3*x 3≤w∧x 3≤z∧x 2+x 3≤p)↔_
 omega
theorem deficit_sum(hj:j<l)(a w z p:ℕ):
  deficit l a w z p (j+1)= ∑x∈Hinge.pool a w z p,if j<x 0 then (l-j) else 0:=by
 rw[←sum_filter,sum_const,smul_eq_mul,mul_comm,deficit]
 split
 · rename_i he
   rw[show l-(j+1)+1=l-j by omega,count]
   apply congrArg ((l-j)*·)
   refine card_nbij' (raise0 (j+1)) (drop0 (j+1)) ?_ ?_ ?_ ?_
   · intro x hx
     have h:=(add_cap x (j+1) _ _ _ _).mpr hx
     rw[Nat.sub_add_cancel he] at h
     exact mem_filter.mpr ⟨h,show j<x 0+(j+1) by omega⟩
   · intro x hx
     obtain⟨h,hx'⟩:=mem_filter.mp hx
     change drop0 (j+1) x∈Hinge.pool (a-(j+1)) w z p
     rw[←add_cap _ (j+1),shrink (by omega:j+1≤x 0),Nat.sub_add_cancel he]
     exact h
   · exact fun x _=>grow _ _
   · exact fun _ hx=>shrink (mem_filter.mp hx).2
 · rename_i he
   have hg:(Hinge.pool a w z p).filter (fun x=>j<x 0)=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain⟨hx,hy⟩:=mem_filter.mp hx
    have hz:=(Hinge.inside.mp hx).1
    rw[deg_eq] at hz;omega
   rw[hg,card_empty,mul_zero]
theorem penalty_sum(hv:v≤l):
  (∑j∈range v,(l-j))+(v+1).choose 2=(l+1)*v:=by
 induction v with
 | zero=>simp
 | succ v ih=>
  specialize ih (by omega)
  rw[sum_range_succ,Nat.choose_succ_succ' (v+1) 1,Nat.choose_one_right,Nat.mul_succ,show 1+1=(2:ℕ) by rfl]
  omega
theorem total_loss(ha:a≤b)(hb:b≤l)(w z p:ℕ):
  (∑j∈range b,deficit l a w z p (j+1))+poles a w z p+(l+1)*depth a w z p =
  (l+1)*degree a w z p:=by
 have hh:(∑j∈range b,deficit l a w z p (j+1)) =
   ∑x∈Hinge.pool a w z p,∑j∈range b,if j<x 0 then l-j else 0:=by
  rw[sum_comm (s:=Hinge.pool a w z p)]
  exact sum_congr rfl fun j hj=>deficit_sum ((mem_range.mp hj).trans_le hb) a w z p
 rw[hh,poles,depth,degree,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
 refine sum_congr rfl fun x hx=> ?_
 have hd:=(Hinge.inside.mp hx).1
 rw[deg_eq] at hd
 have hf:(range b).filter (fun j=>j<x 0)=range (x 0):=by
  ext j
  rw[mem_filter,mem_range,mem_range];omega
 rw[←sum_filter,hf,penalty_sum (by omega),deg_eq,←Nat.mul_add]
 ring
theorem exact_rank(hD:0<D.natDegree)(ha:a≤b)(hb:b≤l)(w z p:ℕ):
  finrank k (poleImg D l a w z p b)+D.natDegree*((l+1)*degree a w z p)=
  D.natDegree*((l+1)*(b*count a w z p+depth a w z p)+poles a w z p):=by
 rw[←total_loss ha hb,mul_add,mul_add,←add_assoc,←add_assoc,rank_depth hD hb]
 ring
end Aster71.DoubleCut
end
end
end DoubleExact
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section DoubleBand
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem core_count(a w z:ℕ):count a w z (w/2)=Clipped.mass a w z:=by
 rw[count,Hinge.pool_full,Clipped.mass]
theorem core_degree(a w z:ℕ):degree a w z (w/2)=Clipped.degC a w z:=by
 rw[degree,Hinge.pool_full,Clipped.degC]
theorem core_depth(a w z:ℕ):depth a w z (w/2)=Clipped.derC a w z:=by
 rw[depth,Hinge.pool_full,Clipped.derC]
theorem core_poles(h:Clipped.Fits a w z):poles a w z (w/2)=Clipped.poleC a w z:=by
 let D₀:=(Polynomial.X:Polynomial ℚ)
 have hd:D₀.natDegree=1:=Polynomial.natDegree_X
 have hd':0<D₀.natDegree:=hd.symm ▸ Nat.zero_lt_one
 have h₀:=exact_rank hd' (show a≤a from le_rfl) le_rfl w z (w/2)
 have h₁:=Clipped.rankC hd' h (show a≤a from le_rfl) le_rfl
 have he:cell ℚ a w z (w/2)=box ℚ a w z:=by
  rw[cell,Hinge.pool_full];rfl
 have hr:poleImg D₀ a a w z (w/2) a=Clipped.shortPole D₀ a a w z a:=by
  rw[poleImg,shelf,he];rfl
 rw[hr,core_degree,core_depth,core_count,hd] at h₀
 rw[hd] at h₁
 omega
def agg(a w z p:ℕ)(f:Shape→ℕ):= ∑x∈Hinge.pool a w z p,f x
theorem restore(hp:2*p≤w)(hk:(3*z≤w∧z+2≤p∧2*w≤5*p+4))(hw:w≤2*p+z)(ha:w≤a)
  (f:Shape→ℕ):
  agg a w z (w/2) f=agg a w z p f +
   ∑i∈range (w/2-p),Hinge.band a (p+1+i) (w-2*(p+1+i)) f:=by
 have h:∀n≤w/2-p,agg a w z (p+n) f=agg a w z p f +
   ∑i∈range n,Hinge.band a (p+1+i) (w-2*(p+1+i)) f:=by
  intro n
  induction n with
  | zero=>simp
  | succ n ih=>
   intro hn
   have hu:=Hinge.pool_step (k:=z) (P:=p+1+n) (R:=w-2*(p+1+n))
    (by omega:w=_) ha (by omega) (by constructor<;>omega) f
   rw[show p+1+n-1=p+n by omega] at hu
   rw[sum_range_succ,←Nat.add_assoc (agg a w z p f),←ih (by omega),show p+n.succ=p+1+n by omega]
   exact hu
 specialize h (w/2-p) le_rfl
 rwa[Nat.add_sub_of_le (by omega:p≤w/2)] at h
def vertex(v:ℤ→ℤ)(r:ℤ):=v r-v (r-1)
theorem along_row(v:ℤ→ℤ)(f:ℕ→ℤ)(h₀:v (-1)=0)(h₁:v (-2)=0)
  (h:∀b≤n,f b=vertex v b-vertex v ((b:ℤ)-1)):
  ∑b∈range (n+1),f b=vertex v n:=by
 induction n with
 | zero=>
  rw[sum_range_one,h 0 le_rfl]
  simp[vertex,h₀,h₁]
 | succ n ih=>
  rw[sum_range_succ,ih (fun b hb=>h b (by omega)),h _ le_rfl,Nat.cast_succ,
   add_sub_cancel_right]
  ring
theorem strips(v:ℤ→ℤ)(h₀:v (-1)=0)(n:ℕ):
  ∑d∈range (n+1),vertex v (n-d:ℕ)=v n:=by
 induction n with
 | zero=>simp[vertex,h₀]
 | succ n ih=>
  rw[sum_range_succ']
  simp only[Nat.succ_sub_succ_eq_sub,Nat.sub_zero,ih]
  rw[vertex,Nat.cast_succ,add_sub_cancel_right]
  ring
theorem cross_section(v:ℤ→ℤ)(f:Shape→ℕ)(a p r:ℕ)(M:ℤ)
  (h₀:v (-1)=0)(h₁:v (-2)=0)
  (h:∀d b,d+b≤r →
   M*((∑i∈range (a-b-p+1),f (vec i b (p-d) d)):ℕ) =
    vertex v b-vertex v ((b:ℤ)-1)):
  M*(Hinge.band a p r f:ℤ)=v r:=by
 rw[Hinge.band,Nat.cast_sum,mul_sum,←strips v h₀ r]
 refine sum_congr rfl fun d hd=> ?_
 rw[mem_range] at hd
 rw[Nat.cast_sum,mul_sum]
 exact along_row _ _ h₀ h₁ fun b hb=>h d b (by omega)
def removed(w p:ℕ)(g:ℤ→ℤ)(M:ℤ):=(Hinge.atEnd w p g/M).toNat
theorem layer_count(hp:2*p≤w)(hk:(3*z≤w∧z+2≤p∧2*w≤5*p+4))(hw:w≤2*p+z)(ha:w≤a)
  (f:Shape→ℕ)(g:ℤ→ℤ)(M:ℤ)(hM:0<M)
  (h:∀P R:ℕ,w=2*P+R→p<P→M*(Hinge.band a P R f:ℤ)=g R-g ((R:ℤ)-2)):
  agg a w z p f=agg a w z (w/2) f-removed w p g M:=by
 rw[restore hp hk hw ha]
 have H:∀n≤w/2-p,M*(∑i∈range n,(Hinge.band a (p+1+i) (w-2*(p+1+i)) f:ℤ)) =
   g ((w:ℤ)-2*p-2)-g ((w:ℤ)-2*(p+n:ℕ)-2):=by
  intro n
  induction n with
  | zero=>simp
  | succ n ih=>
   intro hn
   rw[sum_range_succ,mul_add,ih (by omega),h _ _ (by omega) (by omega),
    show((w-2*(p+1+n):ℕ):ℤ)=(w:ℤ)-2*(p+n:ℕ)-2 by omega,
    show(w:ℤ)-2*(p+n:ℕ)-2-2=(w:ℤ)-2*(p+(n+1):ℕ)-2 by omega]
   omega
 specialize H (w/2-p) le_rfl
 rw[show p+(w/2-p)=w/2 by omega,←Nat.cast_sum] at H
 rw[removed,Hinge.atEnd,←H,Int.mul_ediv_cancel_left _ (ne_of_gt hM),Int.toNat_natCast,
  Nat.add_sub_cancel]
end Aster71.DoubleCut
end
end
end DoubleBand
section DoubleSums
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem sum_first(n:ℕ):
  2*((∑i∈range (n+1),i:ℕ):ℤ)=(n:ℤ)*(n+1):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,Nat.cast_add,mul_add,ih]
  push_cast;ring
theorem sum_second(n:ℕ):
  6*((∑i∈range (n+1),(i+1).choose 2:ℕ):ℤ)=(n:ℤ)*(n+1)*(n+2):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,Nat.cast_add,mul_add,ih,←sum_choose2 (n+1),show(6:ℤ)=3*2 by rfl,
   mul_assoc (3:ℤ) 2,sum_first]
  push_cast;ring
def faceCount(_x:Shape):ℕ:=1
def faceDegree(x:Shape):=x.degree
def faceDepth(x:Shape):=x 1+x 2+x 3
def facePoles(x:Shape):=(x 0+1).choose 2
theorem innerCount(b d p n:ℕ)(hd:d≤p):
  ((∑i∈range (n+1),faceCount (vec i b (p-d) d):ℕ):ℤ)=(n:ℤ)+1:=by
 simp[faceCount]
theorem innerDegree(b d p n:ℕ)(hd:d≤p):
  2*((∑i∈range (n+1),faceDegree (vec i b (p-d) d):ℕ):ℤ) =
   ((n:ℤ)+1)*(n+2*(b+p)):=by
 have he (i:ℕ):faceDegree (vec i b (p-d) d)=i+(b+p):=by
  rw[faceDegree,deg_eq]
  change i+b+(p-d)+d=i+(b+p)
  omega
 simp only[he,sum_add_distrib,sum_const,card_range,smul_eq_mul]
 rw[Nat.cast_add,mul_add,sum_first]
 push_cast;ring
theorem innerDepth(b d p n:ℕ)(hd:d≤p):
  ((∑i∈range (n+1),faceDepth (vec i b (p-d) d):ℕ):ℤ)=((n:ℤ)+1)*(b+p):=by
 have he (i:ℕ):faceDepth (vec i b (p-d) d)=b+p:=by
  change b+(p-d)+d=b+p
  omega
 simp only[he,sum_const,card_range,smul_eq_mul]
 push_cast;rfl
theorem innerPoles(b d p n:ℕ)(hd:d≤p):
  6*((∑i∈range (n+1),facePoles (vec i b (p-d) d):ℕ):ℤ)=(n:ℤ)*(n+1)*(n+2):=
 sum_second n
end Aster71.DoubleCut
end
end
end DoubleSums
end
section
set_option linter.all false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.DoubleCut
set_option backward.isDefEq.respectTransparency false
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
def zoneCount(a p r:ℤ):=
 let q:=a-p
 16*(r+1)*(r+2)*(3*q-r+3)
def arcCount(a w r:ℤ):=
 let q:=2*a-w+2
 (r+2)*(r+4)*(4*q*r+6*q+r^2+2*r)
theorem zoneCount_eq(ha:2*p+r≤a)(hr:r≤p):
  96*(Hinge.band a p r faceCount:ℤ)=zoneCount a p r:=by
 refine cross_section (zoneCount a p) _ _ _ _ _ ?_ ?_ ?_
 · simp[zoneCount]<;>ring
 · simp[zoneCount]<;>ring
 intro d b hd
 rw[innerCount _ _ _ _ (by omega),Nat.cast_sub (by omega:p≤a-b),
  Nat.cast_sub (by omega:b≤a),vertex,vertex]
 unfold zoneCount
 ring
theorem arcCount_eq(ha:2*p+r≤a)(hr:r≤p):
  96*(Hinge.band a p r faceCount:ℤ) =
   arcCount a (2*p+r:ℕ) r-arcCount a (2*p+r:ℕ) ((r:ℤ)-2):=by
 rw[zoneCount_eq ha hr]
 push_cast
 unfold zoneCount arcCount
 ring
def fastCount(a w z p:ℕ):=
 Clipped.massC a w z-removed w p (arcCount a w) 96
theorem fastCount_eq(hp:2*p≤w)(hk:(3*z≤w∧z+2≤p∧2*w≤5*p+4))(hw:w≤2*p+z)(hf:Clipped.Fits a w z):
  count a w z p=fastCount a w z p:=by
 have he (p:ℕ):count a w z p=agg a w z p faceCount:=by
  simp[agg,faceCount,count]
 rw[he,layer_count hp hk hw hf.tall faceCount (arcCount a w) 96 (by decide) ?_,
  ←he,(core_count a w z),hf.massC]
 · rfl
 · intro P R hu hc
   rw[hu]
   have:=hf.tall
   exact arcCount_eq (by omega) (by omega)
end Aster71.DoubleCut
end
end
section
set_option linter.all false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.DoubleCut
set_option backward.isDefEq.respectTransparency false
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
def zoneDegree(a p r:ℤ):=
 let q:=a-p
 80*(r+1)*(r+2)*(12*p*q-4*p*r+12*p+6*q^2+6*q-r^2+r)
def arcDegree(a w r:ℤ):=
 let q:=2*a-w+2
 (r+2)*(r+4)*(20*q^2*r+30*q^2+40*q*r*w-40*q*r+60*q*w-60*q-4*r^3+10*r^2*w-31*r^2+20*r*w-42*r)
theorem zoneDegree_eq(ha:2*p+r≤a)(hr:r≤p):
  1920*(Hinge.band a p r faceDegree:ℤ)=zoneDegree a p r:=by
 refine cross_section (zoneDegree a p) _ _ _ _ _ ?_ ?_ ?_
 · simp[zoneDegree]<;>ring
 · simp[zoneDegree]<;>ring
 intro d b hd
 rw[show(1920:ℤ)=960*2 by rfl,mul_assoc,innerDegree _ _ _ _ (by omega),Nat.cast_sub (by omega:p≤a-b),
  Nat.cast_sub (by omega:b≤a),vertex,vertex]
 unfold zoneDegree
 ring
theorem arcDegree_eq(ha:2*p+r≤a)(hr:r≤p):
  1920*(Hinge.band a p r faceDegree:ℤ) =
   arcDegree a (2*p+r:ℕ) r-arcDegree a (2*p+r:ℕ) ((r:ℤ)-2):=by
 rw[zoneDegree_eq ha hr]
 push_cast
 unfold zoneDegree arcDegree
 ring
def fastDegree(a w z p:ℕ):=
 Clipped.fullC a w z-removed w p (arcDegree a w) 1920
theorem fastDegree_eq(hp:2*p≤w)(hk:(3*z≤w∧z+2≤p∧2*w≤5*p+4))(hw:w≤2*p+z)(hf:Clipped.Fits a w z):
  degree a w z p=fastDegree a w z p:=by
 have he (p:ℕ):degree a w z p=agg a w z p faceDegree:=by
  rfl
 rw[he,layer_count hp hk hw hf.tall faceDegree (arcDegree a w) 1920 (by decide) ?_,
  ←he,(core_degree a w z),hf.fullC]
 · rfl
 · intro P R hu hc
   rw[hu]
   have:=hf.tall
   exact arcDegree_eq (by omega) (by omega)
end Aster71.DoubleCut
end
end
section
set_option linter.all false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.DoubleCut
set_option backward.isDefEq.respectTransparency false
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
def zoneDepth(a p r:ℤ):=
 let q:=a-p
 80*(r+1)*(r+2)*(6*p*q-2*p*r+6*p+2*q*r-r^2+r)
def arcDepth(a w r:ℤ):=
 let q:=2*a-w+2
 (-(r+2)*(r+4)*(5*q*r^2-20*q*r*w+10*q*r-30*q*w+4*r^3-5*r^2*w+21*r^2-10*r*w+22*r))
theorem zoneDepth_eq(ha:2*p+r≤a)(hr:r≤p):
  960*(Hinge.band a p r faceDepth:ℤ)=zoneDepth a p r:=by
 refine cross_section (zoneDepth a p) _ _ _ _ _ ?_ ?_ ?_
 · simp[zoneDepth]<;>ring
 · simp[zoneDepth]<;>ring
 intro d b hd
 rw[innerDepth _ _ _ _ (by omega),Nat.cast_sub (by omega:p≤a-b),
  Nat.cast_sub (by omega:b≤a),vertex,vertex]
 unfold zoneDepth
 ring
theorem arcDepth_eq(ha:2*p+r≤a)(hr:r≤p):
  960*(Hinge.band a p r faceDepth:ℤ) =
   arcDepth a (2*p+r:ℕ) r-arcDepth a (2*p+r:ℕ) ((r:ℤ)-2):=by
 rw[zoneDepth_eq ha hr]
 push_cast
 unfold zoneDepth arcDepth
 ring
def fastDepth(a w z p:ℕ):=
 Clipped.partC a w z-removed w p (arcDepth a w) 960
theorem fastDepth_eq(hp:2*p≤w)(hk:(3*z≤w∧z+2≤p∧2*w≤5*p+4))(hw:w≤2*p+z)(hf:Clipped.Fits a w z):
  depth a w z p=fastDepth a w z p:=by
 have he (p:ℕ):depth a w z p=agg a w z p faceDepth:=by
  rfl
 rw[he,layer_count hp hk hw hf.tall faceDepth (arcDepth a w) 960 (by decide) ?_,
  ←he,(core_depth a w z),hf.partC]
 · rfl
 · intro P R hu hc
   rw[hu]
   have:=hf.tall
   exact arcDepth_eq (by omega) (by omega)
end Aster71.DoubleCut
end
end
section
set_option linter.all false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.DoubleCut
set_option backward.isDefEq.respectTransparency false
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
def zonePoles(a p r:ℤ):=
 let q:=a-p
 96*(r+1)*(r+2)*(10*q^3-10*q^2*r+30*q^2+5*q*r^2-15*q*r+20*q-r^3+3*r^2-2*r)
def arcPoles(a w r:ℤ):=
 let q:=2*a-w+2
 (r+2)*(r+4)*(20*q^3*r+30*q^3+15*q^2*r^2+30*q^2*r+12*q*r^3+63*q*r^2-14*q*r-120*q+2*r^4+12*r^3-8*r^2-48*r)
theorem zonePoles_eq(ha:2*p+r≤a)(hr:r≤p):
  11520*(Hinge.band a p r facePoles:ℤ)=zonePoles a p r:=by
 refine cross_section (zonePoles a p) _ _ _ _ _ ?_ ?_ ?_
 · simp[zonePoles]<;>ring
 · simp[zonePoles]<;>ring
 intro d b hd
 rw[show(11520:ℤ)=1920*6 by rfl,mul_assoc,innerPoles _ _ _ _ (by omega),Nat.cast_sub (by omega:p≤a-b),
  Nat.cast_sub (by omega:b≤a),vertex,vertex]
 unfold zonePoles
 ring
theorem arcPoles_eq(ha:2*p+r≤a)(hr:r≤p):
  11520*(Hinge.band a p r facePoles:ℤ) =
   arcPoles a (2*p+r:ℕ) r-arcPoles a (2*p+r:ℕ) ((r:ℤ)-2):=by
 rw[zonePoles_eq ha hr]
 push_cast
 unfold zonePoles arcPoles
 ring
def fastPoles(a w z p:ℕ):=
 Clipped.extraC a w z-removed w p (arcPoles a w) 11520
theorem fastPoles_eq(hp:2*p≤w)(hk:(3*z≤w∧z+2≤p∧2*w≤5*p+4))(hw:w≤2*p+z)(hf:Clipped.Fits a w z):
  poles a w z p=fastPoles a w z p:=by
 have he (p:ℕ):poles a w z p=agg a w z p facePoles:=by
  rfl
 rw[he,layer_count hp hk hw hf.tall facePoles (arcPoles a w) 11520 (by decide) ?_,
  ←he,(core_poles hf),hf.extraC]
 · rfl
 · intro P R hu hc
   rw[hu]
   have:=hf.tall
   exact arcPoles_eq (by omega) (by omega)
end Aster71.DoubleCut
end
end
