import ProximityPrize.SubmissionLower.FieldPairs18
import ProximityPrize.SubmissionLower.FlowTileSum
import ProximityPrize.SubmissionLower.FlowTileSum
import ProximityPrize.SubmissionLower.EnhanceForce
import ProximityPrize.SubmissionLower.GateMass7112
import ProximityPrize.SubmissionLower.Sky057
import ProximityPrize.SubmissionLower.SkyPackedRows
import ProximityPrize.SubmissionLower.JointSources
import ProximityPrize.SubmissionLower.SkyPackedRows
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Physical.Revised
def limits:Fin 2→ℕ:= ![3119999,276799]
end Atlas71.Physical.Revised
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
section
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:Layers μ}
variable{k l:ℕ}
local notation "unitC" => Atlas71.Physical.factor
section
abbrev tunedBase:=paddedBox threeSlots (Generic 2) (rest orderBoth Atlas71.Physical.Revised.limits)
abbrev tunedLeft:=paddedBox fourSlots (Generic 1) (rest orderS Atlas71.Physical.Revised.limits)
abbrev tunedRight:=paddedBox fourSlots (Generic 1) (rest orderT Atlas71.Physical.Revised.limits)
theorem tuned_left : tunedLeft = liftSystem (Generic 1) (generic slotsS Ω) («Y» * T^276800) := by
 have he : «Y» * T^276800 = boxSpace slots Ω 88024 28896 ![0,276800] := by
  rw[seedBox,pow_zero,mul_one]
 rw[he,alignS.box_eq]
 change boxSpace fourSlots (Generic 1) 88024 28896 _=_
 congr 1;funext i;fin_cases i;rfl
theorem tuned_right : tunedRight = liftSystem (Generic 1) (generic slotsT Ω) («Y» * S^3120000) := by
 have he : «Y» * S^3120000 = boxSpace slots Ω 88024 28896 ![3120000,0] := by
  rw[seedBox,pow_zero,mul_one]
 rw[he,alignT.box_eq]
 change boxSpace fourSlots (Generic 1) 88024 28896 _=_
 congr 1;funext i;fin_cases i;rfl
theorem tuned_base : tunedBase = liftSystem (Generic 2) (generic slots Ω) «Y» := by
 rw [«Y»,alignBoth.box_eq]
 change boxSpace threeSlots (Generic 2) 88024 28896 _=_
 congr 1;funext i;exact Fin.elim0 i
theorem tuned_degree(hp:Parent P axis):
  deg (P.map (generic slots Ω)) tunedBase=88024*degreeG P:=by
 have hd:=generic_dimension slots hp.prime (independent_slots hp.seeds)
 rw[hp.size,Fintype.card_fin] at hd
 have he:dim (P.map (generic slots Ω))=1:=by omega
 rw[deg,he,tuned_base,degreeG,mixed_seed hp.prime hp.size hp.seeds jet_good,
  List.replicate_succ,List.replicate_zero]
 ring
structure Projection where
 e:(Fin 4 ⊕ Fin 1) ≃ Fin 5
 o:(Fin 1 ⊕ Fin 1) ≃ Fin 2
 h:Aligned slots fourSlots e o
 u:System
 v:System
 m:ℕ
 pos:0< m
 lim:rest o Atlas71.Physical.Revised.limits 0+1=m
 gu:Good u
 gv:Good v
 frame:paddedBox fourSlots (Generic 1) (rest o Atlas71.Physical.Revised.limits) =
  liftSystem (Generic 1) (generic e Ω) («Y» * v^m)
 ind:∀{J},J.IsPrime→seedIdeal J= ⊥ → independent e J
 line:∀{J},Line J→independent e J
 proj:∀{J L},J.IsPrime→independent e J→ ProperList L→dim J≤1+L.length →
  mixed J (u::L)=mixed (J.map (generic e Ω)) (L.map (liftSystem (Generic 1) (generic e Ω)))
 drop:∀{J},J.IsPrime→dim J=3→seedIdeal J= ⊥ → mixed J [v,u,v]=0
 both : ∀ {J}, dim J = 3 → mixed J [«Y»,u,v] = mixed J [«Y»,S,T]
 pair:∀{J},dim J=2→mixed J [u,v]=mixed J [S,T]
def firstProjection:Projection where
 e:=slotsS
 o:=orderS
 h:=alignS
 u:=S
 v:=T
 m:=276800
 pos:=by decide
 lim:=rfl
 gu:=S_good
 gv:=T_good
 frame:=tuned_left
 ind:=fun hp hi=>independent_slotsS hp (seed_first hi)
 line:=fun hp=>independent_slotsS hp.prime hp.seed
 proj:=pane_proj directions_slotsS
 drop:=seeds_right
 both:=fun _=>rfl
 pair:=fun _=>rfl
def secondProjection:Projection where
 e:=slotsT
 o:=orderT
 h:=alignT
 u:=T
 v:=S
 m:=3120000
 pos:=by decide
 lim:=rfl
 gu:=T_good
 gv:=S_good
 frame:=tuned_right
 ind:=fun hp hi=>independent_slotsT hp (seed_other hi)
 line:=fun hp=>independent_slotsT hp.prime hp.other
 proj:=pane_proj directions_slotsT
 drop:=by
  intro J hp hd hi
  rw[mixed_perm (I:=J) ((repeat_pair T_good S_good).cons S_good) hd.le
   ((List.Perm.swap S T []).cons S),seeds_left hp hd hi]
 both:=fun hd=>mixed_perm ((repeat_pair T_good S_good).cons jet_good) hd.le
  ((List.Perm.swap S T []).cons «Y»)
 pair:=fun hd=>mixed_perm (repeat_pair T_good S_good) hd.le (List.Perm.swap S T [])
end
section
namespace Projection
variable(p:Projection)
abbrev π:=generic p.e Ω
abbrev image(P:Ideal R):=P.map p.π
abbrev D:=paddedBox fourSlots (Generic 1) (rest p.o Atlas71.Physical.Revised.limits)
abbrev jet := liftSystem (Generic 1) p.π «Y»
def β:ℚ:=p.m/88024
def I (P : Ideal R) := mixed P [«Y»,«Y»,p.u] / 88024^2
def H(P:Ideal R):=degreeG P/2+p.I P/(4*p.β)
def surf (P : Ideal R) := mixed P [«Y»,p.u] / 88024
def count(P:Ideal R):=mixed P [p.u]
def W:ℕ:=spaceMass 4 (rest p.o Atlas71.Physical.Revised.limits)
theorem β_pos:0<p.β:=div_pos (Nat.cast_pos.mpr p.pos) (by norm_num)
theorem W_expr:(p.W:ℚ)=4*p.β*Dual.V*88024^4:=by
 rw[W,spaceMass,Fin.prod_univ_one,p.lim,β,Dual.V]
 norm_num[Nat.factorial]
 ring
theorem dimension(hp:P.IsPrime)(hi:independent p.e P):
  dim (p.image P)+1=dim P:=by
 rw[generic_dimension p.e hp hi,Fintype.card_fin,Nat.add_comm]
theorem center(hp:P.IsPrime)(hi:independent p.e P):
  (p.image P).comap p.π=P:=(generic_prime p.e hp hi).2
theorem prime(hp:P.IsPrime)(hi:independent p.e P):
  (p.image P).IsPrime:=(generic_prime p.e hp hi).1
theorem degree_parent(hp:Parent P axis):
  deg (p.image P) p.D=88024^2*(p.I P+2*p.β*degreeG P):=by
 have hi:=p.ind hp.prime hp.seeds
 have hd:=p.dimension hp.prime hi
 rw[hp.size] at hd
 have he:dim (p.image P)=2:=by omega
 have hf:=jet_good.mul (p.gv.pow p.m)
 have hh:=p.proj hp.prime hi (repeat_pair hf hf) hp.size.le
 rw[deg,he]
 simp only[D,p.frame,List.replicate_succ,List.replicate_zero]
 simp only[List.map_cons,List.map_nil] at hh
 rw[show p.image P=P.map (generic p.e Ω) from rfl,←hh,full_seed p.gu jet_good p.gv hp.size,
  p.drop hp.prime hp.size hp.seeds,p.both hp.size,degreeG,I,β]
 ring
theorem degree_H(hp:Parent P axis):
  deg (p.image P) p.D=88024^2*(4*p.β*p.H P):=by
 rw[p.degree_parent hp,H]
 have:=p.β_pos
 field_simp
 ring
theorem cross_parent(hp:Parent P axis):
  mixed (p.image P) [p.D,p.jet]=88024^2*(p.I P+p.β*degreeG P):=by
 have hi:=p.ind hp.prime hp.seeds
 have hf:=jet_good.mul (p.gv.pow p.m)
 have hh:=p.proj hp.prime hi (repeat_pair hf jet_good) hp.size.le
 simp only[List.map_cons,List.map_nil] at hh
 rw[D,p.frame]
 exact hh.symm.trans (by rw[cross_seed p.gu jet_good p.gv hp.size,p.both hp.size,degreeG,I,β];ring)
theorem degree_surf(hp:Surface P):
  deg (p.image P) p.D=88024*(p.surf P+p.β*surfaceN P):=by
 have hi:=p.ind hp.prime hp.seeds
 have hd:=p.dimension hp.prime hi
 rw[hp.size] at hd
 have he:dim (p.image P)=1:=by omega
 have hf:=jet_good.mul (p.gv.pow p.m)
 have hh := p.proj hp.prime hi (L:=[«Y» * p.v^p.m]) (by simpa [ProperList] using hf) hp.size.le
 rw[deg,he,D,p.frame,List.replicate_succ,List.replicate_zero]
 exact hh.symm.trans (by rw[single_seed p.gu jet_good p.gv hp.size,p.pair hp.size,surf,surfaceN,β];ring)
theorem surf_jet(hp:Surface P):deg (p.image P) p.jet=88024*p.surf P:=by
 have hi:=p.ind hp.prime hp.seeds
 have hd:=p.dimension hp.prime hi
 rw[hp.size] at hd
 have he:dim (p.image P)=1:=by omega
 have hh := p.proj hp.prime hi (L:=[«Y»]) (by simpa [ProperList] using jet_good) hp.size.le
 rw[deg,he,List.replicate_succ,List.replicate_zero]
 exact hh.symm.trans (by rw[mixed_perm (I:=P) (repeat_pair p.gu jet_good) hp.size.le
  (List.Perm.swap «Y» p.u []),surf];ring)
theorem degree_line(hp:Line P):deg (p.image P) p.D=p.count P:=by
 have hd:=p.dimension hp.prime (p.line hp)
 rw[hp.size] at hd
 rw[deg,show dim (p.image P)=0 by omega,List.replicate_zero]
 exact(p.proj hp.prime (p.line hp) (L:=[]) (by simp[ProperList]) hp.size.le).symm
end Projection
end
section
theorem tuned_mass:(spaceMass 3 (rest orderBoth Atlas71.Physical.Revised.limits):ℚ)=Dual.V*88024^3:=by
 norm_num[spaceMass,Dual.V,Nat.factorial]
theorem tuned_jet(hs:ScaleEq G C E)(hp:Parent P axis):
  multiplier axis E*degreeG P/(E*Dual.V)*(spaceMass 3 (rest orderBoth Atlas71.Physical.Revised.limits):ℚ) /
   (Atlas71.Physical.factor C)^2*normal2 axis G C=deg (P.map (generic slots Ω)) tunedBase:=by
 rw[hs.norm,tuned_mass,tuned_degree hp,Dual.V]
 ring
namespace Projection
variable(p:Projection)
def surfQ(E:ℚ)(P:Ideal R):=(p.surf P+p.β*surfaceN P)/(4*p.β*Dual.V*E)
def lineQ(E:ℚ)(P:Ideal R):=p.count P/(4*p.β*Dual.V*E^2)
def actual(E:ℚ)(axis:Bool)(P:Ideal R):=multiplier axis E*p.H P
theorem actual_nn(he:0<E)(hp:Parent P axis):0≤p.actual E axis P:=by
 have hI:0≤p.I P:=div_nonneg
  (mixed_nonneg ((repeat_pair jet_good p.gu).cons jet_good) hp.size.le) (by norm_num)
 exact mul_nonneg (mult_pos he axis).le (add_nonneg (div_nonneg (degreeG_nn hp) (by norm_num))
  (div_nonneg hI (mul_pos (by norm_num) p.β_pos).le))
theorem surf_nn(hp:Surface P):0≤p.surf P:=
 div_nonneg (mixed_nonneg (repeat_pair jet_good p.gu) hp.size.le) (by norm_num)
theorem surfQ_nn(he:0<E)(hp:Surface P):0≤p.surfQ E P:=by
 have hn:0≤ surfaceN P:=mixed_nonneg seeds_proper hp.size.le
 have:=p.β_pos
 have:=Dual.V_pos
 exact div_nonneg (add_nonneg (p.surf_nn hp) (mul_nonneg p.β_pos.le hn)) (by positivity)
theorem lineQ_nn(he:0<E)(hp:Line P):0≤p.lineQ E P:=by
 have:=p.β_pos
 have:=Dual.V_pos
 exact div_nonneg (mixed_nonneg (l:=[p.u]) (by simpa[ProperList] using p.gu) hp.size.le) (by positivity)
theorem weight_parent(hs:ScaleEq G C E)(hp:Parent P axis):
  p.actual E axis P/(E*Dual.V)*p.W/(Atlas71.Physical.factor C)^2*normal2 axis G C =
   deg (p.image P) p.D:=by
 rw[actual,hs.norm,p.W_expr,p.degree_H hp,Dual.V]
 ring
theorem weight_surf(hs:ScaleEq G C E)(hp:Surface P):
  p.surfQ E P*p.W/(Atlas71.Physical.factor C)^3*(C*C*G:ℕ)=deg (p.image P) p.D:=by
 rw[surfQ,p.W_expr,p.degree_surf hp,Atlas71.Physical.factor]
 push_cast
 rw[hs.ratio]
 have hc:(0:ℚ)<C:=Nat.cast_pos.mpr hs.pos
 have:=hs.large
 have:=p.β_pos
 have:=Dual.V_pos
 field_simp
theorem weight_line(hs:ScaleEq G C E)(hp:Line P):
  p.lineQ E P*p.W/(Atlas71.Physical.factor C)^4*(C*C*G^2:ℕ)=deg (p.image P) p.D:=by
 rw[lineQ,p.W_expr,p.degree_line hp,Atlas71.Physical.factor]
 push_cast
 rw[hs.ratio]
 have hc:(0:ℚ)<C:=Nat.cast_pos.mpr hs.pos
 have:=hs.large
 have:=p.β_pos
 have:=Dual.V_pos
 field_simp
end Projection
end
section
namespace Projection
variable(p:Projection){M:Ideal (MvPolynomial (Fin 4) (Generic 1))}
theorem direct:Restriction p.π:=restricted p.e Ω
theorem child_ind(h:Child P k):independent p.e P:=
 h.elim (fun hl=>p.line hl.2) (fun hs=>p.ind hs.2.prime hs.2.seeds)
theorem shift(hm:M.IsPrime):dim (M.comap p.π)=dim M+1:=by
 have h:=project_dimension (fraction_model Ω (Fin 1)) (generic_right p.e Ω)
  (fun i=>⟨p.e (.inl i),generic_left p.e Ω i⟩) hm (parameter_trdeg Ω (Fin 1))
 rw[Fintype.card_fin,Nat.add_comm] at h
 exact h
theorem compare(hp:P.IsPrime)(hi:independent p.e P)(hj:J.IsPrime)
  (hj':independent p.e J)(h:p.image P≤p.image J):P≤J:=by
 have he:=Ideal.comap_mono (f:=p.π) h
 rwa[p.center hp hi,p.center hj hj'] at he
theorem lift_strict(hp:P.IsPrime)(hi:independent p.e P)(h:M<p.image P):
  M.comap p.π<P:=by
 conv_rhs=>rw[←p.center hp hi]
 exact lt_of_le_not_ge (Ideal.comap_mono h.le) (fun he=>h.not_ge (p.direct.eq_le he))
theorem height_eq(hp:P.IsPrime)(hi:independent p.e P):
  height N p.π (unitC C) (p.image P)=age N C P:=by
 rw[height,p.center hp hi];rfl
theorem depth_parent(hp:Parent P axis)(ht:Early N C P z s x)
  (a:ℚ)(hm:M.IsPrime)(h:M<p.image P)(hd:dim M<4):
  parentFloor a z s (dim M)≤height N p.π (unitC C) M:=by
 have hl:=p.lift_strict hp.prime (p.ind hp.prime hp.seeds) h
 have hh:=dim_strict (hm.comap p.π) hl hp.prime.ne_top
 rw[hp.size,p.shift hm] at hh
 have he:dim M=3:=by omega
 rw[he]
 exact ht.2 _ (hm.comap _) hl (by rw[p.shift hm,he])
theorem depth_child(hp:Child P k)(ht:Later N C P k z s b r)
  (a:ℚ)(hm:M.IsPrime)(h:M<p.image P)(hd:dim M<4):
  childFloor a z s r (dim M)≤height N p.π (unitC C) M:=by
 have hl:=p.lift_strict hp.prime (p.child_ind hp) h
 have hh:=dim_strict (hm.comap p.π) hl hp.prime.ne_top
 rw[hp.size,p.shift hm] at hh
 have h₀:1≤dim M:=by omega
 interval_cases he:dim M
 · exact ht.2.2.2 _ (hm.comap _) hl (by rw[p.shift hm,he])
 · exact ht.2.2.1 _ (hm.comap _) hl (by rw[p.shift hm,he])
 · exact ht.2.1 _ (hm.comap _) hl (by rw[p.shift hm,he])
end Projection
end
section
namespace Projection
variable(p:Projection)
def cost(E:ℚ)(P:Ideal R)(k:ℕ):=if k=0 then p.lineQ E P else p.surfQ E P
def scaleChild(G C k:ℕ):=C*C*G^(2-k)
theorem parent_probe(q:Weigh N G C)(hp:Parent P axis):
  ∃Q:Probe N p.π (p.image P) 4 (normal2 axis G C),Accounts Q 1:=by
 have hi:=p.ind hp.prime hp.seeds
 apply q.parent p.direct (p.prime hp.prime hi) _ _ rfl
 · rw[p.center hp.prime hi];exact hp
 · rw[p.center hp.prime hi];exact p.dimension hp.prime hi
theorem child_probe(q:Weigh N G C)(hp:Child P k):
  ∃Q:Probe N p.π (p.image P) 4 (scaleChild G C k),Accounts Q 1:=by
 have hi:=p.child_ind hp
 have hc:=p.center hp.prime hi
 have h:=q.two p.direct (p.prime hp.prime hi) (by rw[hc];exact hp.light)
  (by rw[hc,hp.size];have:=hp.small;omega)
  (r:=1) (by rw[hc];exact p.dimension hp.prime hi) (n:=4) rfl
 rw[hc,hp.size,show 3-(k+1)=2-k by omega] at h
 exact h
theorem child_nonneg(hs:0<E)(hp:Child P k):0≤p.cost E P k:=by
 rcases hp with ⟨rfl,h⟩|⟨rfl,h⟩
 · exact p.lineQ_nn hs h
 · exact p.surfQ_nn hs h
theorem weight_child(hs:ScaleEq G C E)(hp:Child P k):
  p.cost E P k*p.W/(unitC C)^(4-k)*scaleChild G C k=deg (p.image P) p.D:=by
 rcases hp with ⟨rfl,h⟩|⟨rfl,h⟩
 · exact p.weight_line hs h
 · rw[scaleChild,show 2-1=1 by decide,pow_one]
   exact p.weight_surf hs h
theorem site_parent(q:Weigh N G C)(hs:ScaleEq G C E)(hp:Parent P axis)
  (ht:Early N C P z s x)(a:ℚ):
  Site N p.π p.D (unitC C) p.W 4 (p.image P) x (p.actual E axis P/(E*Dual.V)) 2
   (parentFloor a z s):=by
 have hi:=p.ind hp.prime hp.seeds
 obtain⟨Q,hQ⟩:=p.parent_probe q hp
 exact⟨Nat.succ.inj ((p.dimension hp.prime hi).trans hp.size),
  div_nonneg (p.actual_nn hs.large hp) (mul_pos hs.large Dual.V_pos).le,
  ⟨_,⟨Q⟩,(p.weight_parent hs hp).le⟩,
  (p.height_eq hp.prime hi).le.trans ht.1,fun _=>p.depth_parent hp ht a⟩
theorem site_child(q:Weigh N G C)(hs:ScaleEq G C E)(hp:Child P k)
  (ht:Later N C P k z s b r)(a:ℚ):
  Site N p.π p.D (unitC C) p.W 4 (p.image P) (baseTime z b k) (p.cost E P k) k
   (childFloor a z s r):=by
 have hi:=p.child_ind hp
 obtain⟨Q,hQ⟩:=p.child_probe q hp
 exact⟨Nat.succ.inj ((p.dimension hp.prime hi).trans hp.size),p.child_nonneg hs.large hp,
  ⟨_,⟨Q⟩,(p.weight_child hs hp).le⟩,
  (p.height_eq hp.prime hi).le.trans ht.1,fun _=>p.depth_child hp ht a⟩
theorem parent_mass(q:Weigh N G C)(hp:Parent P axis)(hj:Child J k)(h:P≤J)
  {Q:Probe N p.π (p.image J) 4 l}(hq:Accounts Q 1):
  (normal2 axis G C:ℚ)≤Q.T.mass 2 (p.image P):=by
 have hi:=p.ind hp.prime hp.seeds
 have hc:=p.center hp.prime hi
 have hd:=Nat.succ.inj ((p.dimension hp.prime hi).trans hp.size)
 change dim (p.image P)=2 at hd
 have hr:=hq (p.image P) (p.prime hp.prime hi) (Ideal.map_mono h)
  (by rw[hc,hd,hp.size]) (by omega)
 rw[hc,hd] at hr
 exact hr _ (q.floor hp)
end Projection
end
section
def baseProjection:Lens (Fin 3) (Fin 0) (Fin 2) where
 e:=slots
 u:=threeSlots
 lim:=rest orderBoth Atlas71.Physical.Revised.limits
 n:=1
 card:=Fintype.card_fin _
 add:=by simp
 coeff:=1
 positive:=zero_lt_one
 magnitude:=intrinsic
 price:=alignBoth.first_rate _
 rel:=by intro F;rw[one_mul]
 dvd:=intrinsic_dvd
 primary:=fun hp=>independent_slots hp.seeds
 bill:=fun E axis P=>multiplier axis E*degreeG P
 nn:=fun he hp=>mul_nonneg (mult_pos he _).le (degreeG_nn hp)
 degree:=tuned_jet
def Projection.rate(p:Projection)(F:R):=3/4*intrinsic F +
 (wt (seedF slots (p.o (.inl 0))) F:ℚ)*88024/(4*((rest p.o Atlas71.Physical.Revised.limits 0:ℚ)+1))
def Projection.lens(p:Projection):Lens (Fin 4) (Fin 1) (Fin 1) where
 e:=p.e
 u:=fourSlots
 lim:=rest p.o Atlas71.Physical.Revised.limits
 n:=2
 card:=Fintype.card_fin _
 add:=by simp
 coeff:=3/4
 positive:=by norm_num
 magnitude:=p.rate
 price:=p.h.other_rate _
 rel:=by intro F;unfold rate;exact le_add_of_nonneg_right (by positivity)
 dvd:=by
  intro F H hd hn
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (intrinsic_dvd hd hn) (by norm_num)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (wt_divisor (seedF_add slots _) hd hn)) (by norm_num)
 primary:=fun hp=>p.ind hp.prime hp.seeds
 bill:=p.actual
 nn:=p.actual_nn
 degree:=p.weight_parent
end
section
namespace Projection
variable(p:Projection)
variable{ι:Type}{U₀:Finset ι}{M:ι→Ideal R}
variable{f:ι→Bool}{t:ι→ℚ}{d₀:ι→ℕ}
local instance:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
def payment(E b r:ℚ)(P:Ideal R)(k:ℕ):=share b k r (p.cost E P k)
theorem pay_nn(hs:0<E)(hb:0≤b)(hr:0≤r)(hp:Child P k):
  0≤p.payment E b r P k:=by
 have:=p.child_nonneg hs hp
 unfold payment share
 split<;>positivity
theorem coarse(q:Weigh N G C)(hs:ScaleEq G C E)(hz:0≤z)(hs':0<s)
  (hF:Focus N p.π fourSlots (rest p.o Atlas71.Physical.Revised.limits) (unitC C) 4 rows)
  (hn:Set.InjOn M U₀)(hp:∀i∈U₀,Parent (M i) (f i))
  (ht:∀i∈U₀,Early N C (M i) z s (t i))(hl:∀i∈U₀,z≤t i):
  CoarseSource rows z s (E*Dual.V) U₀ (fun i=>p.actual E (f i) (M i)) t:=by
 refine hF.coarse (L:=fun i=>p.image (M i)) hs' hz (mul_pos hs.large Dual.V_pos) ?_
  (fun i hi=>p.site_parent q hs (hp i hi) (ht i hi)) hl
 intro i hi j hj h
 have h₁:=hp i hi
 have h₂:=hp j hj
 have h₃:=p.compare h₁.prime (p.ind h₁.prime h₁.seeds) h₂.prime (p.ind h₂.prime h₂.seeds) h
 exact hn hi hj (prime_eq_of_dim h₁.prime h₂.prime.ne_top h₃ (by rw[h₁.size,h₂.size]))
theorem child_compare(hn:∀i∈U₀, ∀j∈U₀,M i≤M j→i=j)
  (hp:∀i∈U₀,Child (M i) (d₀ i)):
  ∀i∈U₀, ∀j∈U₀,p.image (M i)≤p.image (M j)→i=j:=by
 intro i hi j hj h
 exact hn i hi j hj (p.compare (hp i hi).prime (p.child_ind (hp i hi)) (hp j hj).prime
  (p.child_ind (hp j hj)) h)
end Projection
end
end
section
open Iris71.Dual (val)
open scoped Classical
local notation "unitC" => Atlas71.Physical.factor
structure WindowSurvey(N:Net Ω (Fin 5)) (G C:ℕ) (E:ℚ) {M:ℕ}
  (tab:Layers (val M)):Prop where
 weights:Weigh N G C
 scale:ScaleEq G C E
 box:∀j,N.V j≤boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits
 five:Focus N (AlgHom.id Ω R) slots Atlas71.Physical.Revised.limits (unitC C) 5 tab
 base:Focus N (generic slots Ω) threeSlots (rest orderBoth Atlas71.Physical.Revised.limits) (unitC C) 3 tab
 left:Focus N (generic slotsS Ω) fourSlots (rest orderS Atlas71.Physical.Revised.limits) (unitC C) 4 tab
 right:Focus N (generic slotsT Ω) fourSlots (rest orderT Atlas71.Physical.Revised.limits) (unitC C) 4 tab
 raw:∀i<tab.n, ∃j:ℕ,(j:ℚ)/unitC C=tab.level i ∧
  tab.R i≤6*(finrank Ω (N.V j):ℚ)/(92151602049024 * ∏u,((Atlas71.Physical.Revised.limits u:ℚ)+1))
end
section
open scoped Classical
section
local instance tunedCrossInf1:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
local instance tunedCrossInf2:Infinite (Generic 2):=Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
variable{U V:System}{c f:R}{r:ℚ}{d e:ℕ→ℕ}
theorem tuned_transverse_width(hc:c≠0)(hpr:Primitive V)
  (hf:f∈V)(ht:Attains slots V f)
  (q:LayerData threeSlots (rest orderBoth Atlas71.Physical.Revised.limits)
   (liftSystem (Generic 2) (generic slots Ω) (multiple c V)) 3 r d)
  (p:LayerData fourSlots (rest orderS Atlas71.Physical.Revised.limits)
   (liftSystem (Generic 1) (generic slotsS Ω) (multiple c V)) 4 r e):
  4*ratio e 1-3*ratio d 1=((wt (seedF slots 1) f:ℚ)+1)/276800:=by
 obtain⟨a,ha,ha',haj,hai,_⟩:=LayerData.first_width (n:=1) alignBoth hc hpr hf ht q
 obtain⟨b,hb,hb',hbj,hbi,hbs⟩:=LayerData.first_width (n:=2) alignS hc hpr hf ht p
 have ht₃:=unit3 (E:=threeSlots) (rest orderBoth Atlas71.Physical.Revised.limits) ha
 have ht₄:=unit4 (E:=fourSlots) (rest orderS Atlas71.Physical.Revised.limits) hb
 have hd:d 0=spaceMass 3 (rest orderBoth Atlas71.Physical.Revised.limits):=q.volume
 have he:e 0=spaceMass 4 (rest orderS Atlas71.Physical.Revised.limits):=p.volume
 have hi:orderS (.inl 0)=1:=rfl
 have hl:rest orderS Atlas71.Physical.Revised.limits 0=276799:=rfl
 rw[ha',haj,hai,←hd] at ht₃
 rw[hb',hbj,hbi,hbs 0,hi,hl,←he] at ht₄
 unfold Atlas71.Multi.normalized at ht₃ ht₄
 unfold ratio
 push_cast at ht₄
 rw[mul_div_right_comm] at ht₃ ht₄
 linarith only[ht₃,ht₄]
end
section
local instance tunedCrossInf3:Infinite (Generic 2):=Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
variable{U V:System}{c f:R}{r:ℚ}{d e:ℕ→ℕ}
theorem tuned_transverse_count(hc:c≠0)[Module.Finite Ω V]
  (hf:f∈V)(ht:Attains slots V f)
  (hv:V≤boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits):
  finrank Ω (multiple c V)≤3120000*(wt (seedF slots 1) f+1) *
   finrank (Generic 2) (liftSystem (Generic 2) (generic slots Ω) (multiple c V)):=by
 have h:=alignBoth.rank MonomialOrder.lex ht.2
 rw[rank_multiple_eq hc,lift_multiple,
  rank_multiple_eq ((map_ne_zero_iff _ (generic_injective slots Ω)).mpr hc)]
 refine h.trans (Nat.mul_le_mul_right _ ?_)
 rw[Fin.prod_univ_two]
 change (wt (seedF slots 0) f+1)*(wt (seedF slots 1) f+1)≤_
 have hs:wt (seedF slots 0) f≤3119999:=((box_mem slots).mp (hv hf)).2.2 0
 exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hs)
theorem tuned_transverse_rank
  (hv:U≤boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits)
  (hr:r≤6*(finrank Ω U:ℚ)/(92151602049024 * ∏u,((Atlas71.Physical.Revised.limits u:ℚ)+1)))
  (q:LayerData threeSlots (rest orderBoth Atlas71.Physical.Revised.limits)
   (liftSystem (Generic 2) (generic slots Ω) U) 3 r d)
  (p:LayerData fourSlots (rest orderS Atlas71.Physical.Revised.limits)
   (liftSystem (Generic 1) (generic slotsS Ω) U) 4 r e):
  r≤ min 1 (4*p.four.r₁-3*q.three.r₁)*q.three.r₃:=by
 have hn:U≠ ⊥ := by
  intro hz
  have hh:liftSystem (Generic 2) (generic slots Ω) U= ⊥ := by simp[liftSystem,hz]
  apply q.pos
  rw[hh]
  exact bot_unique (enlarge_le (by intro f hf _ _;rw[Submodule.mem_bot] at hf;simp[hf]))
 obtain⟨c,hc,hdiv,hpr⟩:=split_content hn
 let V:=discount U c
 have hV:V≤boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits:=
  fun _ h=>divide_box slots hc (hv h)
 have:=(box_good slots Ω 88021 28892 Atlas71.Physical.Revised.limits).2
 have:Module.Finite Ω V:=Submodule.finiteDimensional_of_le hV
 obtain⟨⟨f,hf⟩,ht⟩:=(general_attain slots (show V≠ ⊥ from discount_ne hn hdiv)).choose
 have he:multiple c V=U:=multiple_discount U hdiv
 have hw:=tuned_transverse_width (d:=d) (e:=e) (r:=r) hc hpr hf ht
  (by rw[he];exact q) (by rw[he];exact p)
 have hc':=tuned_transverse_count hc hf ht hV
 rw[he] at hc'
 have hm:=q.full_rank MonomialOrder.lex (alignBoth.box_le hv)
 have ht':wt (seedF slots 1) f≤276799:=((box_mem slots).mp (hV hf)).2.2 1
 have hl:((wt (seedF slots 1) f:ℚ)+1)/276800≤1:=by
  have:(wt (seedF slots 1) f:ℚ)≤276799:=by exact_mod_cast ht'
  linarith
 change r≤ min 1 (4*ratio e 1-3*ratio d 1)*ratio d 3
 rw[hw,min_eq_right hl]
 refine hr.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity)))
 have hh:=Nat.cast_le (α:=ℚ) |>.mpr hc'
 norm_num[Fin.prod_univ_two,Atlas71.Physical.Revised.limits] at hh ⊢
 linarith only[hh]
end
section
open Iris71.Dual (val)
open Iris71.Certificate (Parameters)
variable{G C:ℕ}{N:Net Ω (Fin 5)}{E:ℚ}
variable{M:ℕ}{tab:Layers (val M)}
local notation "unitC" => Atlas71.Physical.factor
theorem WindowSurvey.cross(ss:WindowSurvey N G C E tab){i t j:ℕ}{d f:ℕ→ℕ}
  (hi:i<tab.n)(ht:(t:ℚ)/unitC C=tab.level i)
  (hj:(j:ℚ)/unitC C=tab.level i)
  (q:LayerData threeSlots (rest orderBoth Atlas71.Physical.Revised.limits)
   (liftSystem (Generic 2) (generic slots Ω) (N.V t)) 3 (tab.R i) d)
  (u:LayerData fourSlots (rest orderS Atlas71.Physical.Revised.limits)
   (liftSystem (Generic 1) (generic slotsS Ω) (N.V j)) 4 (tab.R i) f):
  tab.R i≤ min 1 (4*u.four.r₁-3*q.three.r₁)*q.three.r₃:=by
 obtain⟨k,hk,hr⟩:=ss.raw i hi
 have hu (a b:ℕ) (he:(a:ℚ)/unitC C=b/unitC C):a=b:=by
  have h:=congrArg (fun x:ℚ=>x*unitC C) he
  simp only[div_mul_cancel₀ _ ss.scale.fac.ne'] at h
  exact_mod_cast h
 have h₁:=hu j t (hj.trans ht.symm)
 have h₂:=hu k t (hk.trans ht.symm)
 subst j k
 exact tuned_transverse_rank (ss.box t) hr q u
theorem WindowSurvey.synchronized(ss:WindowSurvey N G C E tab){i:ℕ}
  (hi:i<tab.n)(hr:0<tab.R i):
  ∃(t:ℕ) (d f:ℕ→ℕ),t≤N.T∧(t:ℚ)/unitC C=tab.level i ∧
   ∃(q:LayerData threeSlots (rest orderBoth Atlas71.Physical.Revised.limits)
    (liftSystem (Generic 2) (generic slots Ω) (N.V t)) 3 (tab.R i) d)
    (u:LayerData fourSlots (rest orderS Atlas71.Physical.Revised.limits)
    (liftSystem (Generic 1) (generic slotsS Ω) (N.V t)) 4 (tab.R i) f),
    tab.R i≤ min 1 (4*u.four.r₁-3*q.three.r₁)*q.three.r₃:=by
 obtain⟨t,d,ht,he,q⟩:=ss.base.layer i hi hr
 obtain⟨j,f,_,hj,u⟩:=ss.left.layer i hi hr
 have hh:j=t:=by
  have h:=congrArg (fun x:ℚ=>x*unitC C) (hj.trans he.symm)
  simp only[div_mul_cancel₀ _ ss.scale.fac.ne'] at h
  exact_mod_cast h
 subst j
 exact⟨t,d,f,ht,he,q,u,ss.cross hi he he q u⟩
end
section
local instance tunedRevInf1:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
variable{U V:System}{c f:R}{r:ℚ}{d e:ℕ→ℕ}
theorem tuned_reverse_width(hc:c≠0)(hpr:Primitive V)
  (hf:f∈V)(ht:Attains slots V f)
  (hv:V≤boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits)
  (q:LayerData fourSlots (rest orderT Atlas71.Physical.Revised.limits)
   (liftSystem (Generic 1) (generic slotsT Ω) (multiple c V)) 4 r d)
  (p:LayerData fourSlots (rest orderS Atlas71.Physical.Revised.limits)
   (liftSystem (Generic 1) (generic slotsS Ω) (multiple c V)) 4 r e):
  ((wt (seedF slots 1) f:ℚ)+1)/276800≤ min 1 (1+4*ratio e 1-4*ratio d 1):=by
 obtain⟨a,ha,ha',haj,hai,has⟩:=LayerData.first_width (n:=2) alignT hc hpr hf ht q
 obtain⟨b,hb,hb',hbj,hbi,hbs⟩:=LayerData.first_width (n:=2) alignS hc hpr hf ht p
 have ht₃:=unit4 (E:=fourSlots) (rest orderT Atlas71.Physical.Revised.limits) ha
 have ht₄:=unit4 (E:=fourSlots) (rest orderS Atlas71.Physical.Revised.limits) hb
 have hd:d 0=spaceMass 4 (rest orderT Atlas71.Physical.Revised.limits):=q.volume
 have he:e 0=spaceMass 4 (rest orderS Atlas71.Physical.Revised.limits):=p.volume
 have hi:orderS (.inl 0)=1:=rfl
 have hl:rest orderS Atlas71.Physical.Revised.limits 0=276799:=rfl
 have hi':orderT (.inl 0)=0:=rfl
 have hl':rest orderT Atlas71.Physical.Revised.limits 0=3119999:=rfl
 rw[ha',haj,hai,has 0,hi',hl',←hd] at ht₃
 rw[hb',hbj,hbi,hbs 0,hi,hl,←he] at ht₄
 unfold Atlas71.Multi.normalized at ht₃ ht₄
 unfold ratio
 push_cast at ht₃ ht₄
 rw[mul_div_right_comm] at ht₃ ht₄
 have h₀:(wt (seedF slots 0) f:ℚ)≤3119999:=by
  exact_mod_cast (show wt (seedF slots 0) f≤3119999 from ((box_mem slots).mp (hv hf)).2.2 0)
 have h₁:(wt (seedF slots 1) f:ℚ)≤276799:=by
  exact_mod_cast (show wt (seedF slots 1) f≤276799 from ((box_mem slots).mp (hv hf)).2.2 1)
 exact le_min (by linarith only[h₁]) (by linarith only[ht₃,ht₄,h₀])
theorem tuned_reverse_rank
  (hv:U≤boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits)
  (hr:r≤6*(finrank Ω U:ℚ)/(92151602049024 * ∏u,((Atlas71.Physical.Revised.limits u:ℚ)+1)))
  (q:LayerData fourSlots (rest orderT Atlas71.Physical.Revised.limits)
   (liftSystem (Generic 1) (generic slotsT Ω) U) 4 r d)
  (p:LayerData fourSlots (rest orderS Atlas71.Physical.Revised.limits)
   (liftSystem (Generic 1) (generic slotsS Ω) U) 4 r e):
  r≤ min 1 (1+4*p.four.r₁-4*q.four.r₁)*q.four.r₄:=by
 have hn:U≠ ⊥ := by
  intro hz
  have hh:liftSystem (Generic 1) (generic slotsT Ω) U= ⊥ := by simp[liftSystem,hz]
  apply q.pos
  rw[hh]
  exact bot_unique (enlarge_le (by intro f hf _ _;rw[Submodule.mem_bot] at hf;simp[hf]))
 obtain⟨c,hc,hdiv,hpr⟩:=split_content hn
 let V:=discount U c
 have hV:V≤boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits:=
  fun _ h=>divide_box slots hc (hv h)
 have:=(box_good slots Ω 88021 28892 Atlas71.Physical.Revised.limits).2
 have:Module.Finite Ω V:=Submodule.finiteDimensional_of_le hV
 obtain⟨⟨f,hf⟩,ht⟩:=(general_attain slots (show V≠ ⊥ from discount_ne hn hdiv)).choose
 have he:multiple c V=U:=multiple_discount U hdiv
 have hw:=tuned_reverse_width (d:=d) (e:=e) (r:=r) hc hpr hf ht hV
  (by rw[he];exact q) (by rw[he];exact p)
 have hc':finrank Ω (multiple c V)≤(wt (seedF slots 1) f+1) *
   finrank (Generic 1) (liftSystem (Generic 1) (generic slotsT Ω) (multiple c V)):=by
  rw[rank_multiple_eq hc,lift_multiple,
   rank_multiple_eq ((map_ne_zero_iff _ (generic_injective slotsT Ω)).mpr hc)]
  have hh:=alignT.rank MonomialOrder.lex ht.2
  rw[Fin.prod_univ_one] at hh
  exact hh
 rw[he] at hc'
 have hm:=q.full_rank MonomialOrder.lex (alignT.box_le hv)
 change r≤ min 1 (1+4*ratio e 1-4*ratio d 1)*ratio d 4
 refine hr.trans (le_trans ?_ (mul_le_mul hw hm (by positivity) (le_trans (by positivity) hw)))
 have hh:=Nat.cast_le (α:=ℚ) |>.mpr hc'
 have hl':rest orderT Atlas71.Physical.Revised.limits 0=3119999:=rfl
 rw[Fin.prod_univ_one,hl']
 norm_num[Fin.prod_univ_two,Atlas71.Physical.Revised.limits] at hh ⊢
 linarith only[hh]
end
section
open Iris71.Dual (val)
open Iris71.Certificate (Parameters)
variable{G C:ℕ}{N:Net Ω (Fin 5)}{E:ℚ}
variable{M:ℕ}{tab:Layers (val M)}
local notation "unitC" => Atlas71.Physical.factor
theorem WindowSurvey.reverseSynchronized(ss:WindowSurvey N G C E tab){i:ℕ}
  (hi:i<tab.n)(hr:0<tab.R i):
  ∃(t:ℕ) (d f:ℕ→ℕ),t≤N.T∧(t:ℚ)/unitC C=tab.level i ∧
   ∃(q:LayerData fourSlots (rest orderT Atlas71.Physical.Revised.limits)
    (liftSystem (Generic 1) (generic slotsT Ω) (N.V t)) 4 (tab.R i) d)
    (u:LayerData fourSlots (rest orderS Atlas71.Physical.Revised.limits)
    (liftSystem (Generic 1) (generic slotsS Ω) (N.V t)) 4 (tab.R i) f),
    tab.R i≤ min 1 (1+4*u.four.r₁-4*q.four.r₁)*q.four.r₄:=by
 obtain⟨t,d,ht,he,q⟩:=ss.right.layer i hi hr
 obtain⟨j,f,_,hj,u⟩:=ss.left.layer i hi hr
 obtain⟨k,hk,hm⟩:=ss.raw i hi
 have hu (a:ℕ) (he':(a:ℚ)/unitC C=tab.level i):a=t:=by
  have h:=congrArg (fun x:ℚ=>x*unitC C) (he'.trans he.symm)
  simp only[div_mul_cancel₀ _ ss.scale.fac.ne'] at h
  exact_mod_cast h
 have h₁:=hu j hj
 have h₂:=hu k hk
 subst j k
 exact⟨t,d,f,ht,he,q,u,tuned_reverse_rank (ss.box t) hm q u⟩
end
section
local instance otherInf1:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
local instance otherInf2:Infinite (Generic 2):=Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
variable{U V:System}{c f:R}{r:ℚ}{d e:ℕ→ℕ}
theorem other_width(hc:c≠0)(hpr:Primitive V)
  (hf:f∈V)(ht:Attains slots V f)
  (q:LayerData threeSlots (rest orderBoth Atlas71.Physical.Revised.limits)
   (liftSystem (Generic 2) (generic slots Ω) (multiple c V)) 3 r d)
  (p:LayerData fourSlots (rest orderT Atlas71.Physical.Revised.limits)
   (liftSystem (Generic 1) (generic slotsT Ω) (multiple c V)) 4 r e):
  4*ratio e 1-3*ratio d 1=((wt (seedF slots 0) f:ℚ)+1)/3120000:=by
 obtain⟨a,ha,ha',haj,hai,_⟩:=LayerData.first_width (n:=1) alignBoth hc hpr hf ht q
 obtain⟨b,hb,hb',hbj,hbi,hbs⟩:=LayerData.first_width (n:=2) alignT hc hpr hf ht p
 have ht₃:=unit3 (E:=threeSlots) (rest orderBoth Atlas71.Physical.Revised.limits) ha
 have ht₄:=unit4 (E:=fourSlots) (rest orderT Atlas71.Physical.Revised.limits) hb
 have hd:d 0=spaceMass 3 (rest orderBoth Atlas71.Physical.Revised.limits):=q.volume
 have he:e 0=spaceMass 4 (rest orderT Atlas71.Physical.Revised.limits):=p.volume
 have hi:orderT (.inl 0)=0:=rfl
 have hl:rest orderT Atlas71.Physical.Revised.limits 0=3119999:=rfl
 rw[ha',haj,hai,←hd] at ht₃
 rw[hb',hbj,hbi,hbs 0,hi,hl,←he] at ht₄
 unfold Atlas71.Multi.normalized at ht₃ ht₄
 unfold ratio
 push_cast at ht₄
 rw[mul_div_right_comm] at ht₃ ht₄
 linarith only[ht₃,ht₄]
end
section
local instance otherInf3:Infinite (Generic 2):=Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
variable{U V:System}{c f:R}{r:ℚ}{d e:ℕ→ℕ}
theorem other_count(hc:c≠0)[Module.Finite Ω V]
  (hf:f∈V)(ht:Attains slots V f)
  (hv:V≤boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits):
  finrank Ω (multiple c V)≤276800*(wt (seedF slots 0) f+1) *
   finrank (Generic 2) (liftSystem (Generic 2) (generic slots Ω) (multiple c V)):=by
 have h:=alignBoth.rank MonomialOrder.lex ht.2
 rw[rank_multiple_eq hc,lift_multiple,
  rank_multiple_eq ((map_ne_zero_iff _ (generic_injective slots Ω)).mpr hc)]
 refine h.trans (Nat.mul_le_mul_right _ ?_)
 rw[Fin.prod_univ_two]
 change (wt (seedF slots 0) f+1)*(wt (seedF slots 1) f+1)≤_
 rw[Nat.mul_comm (wt (seedF slots 0) f+1)]
 have hs:wt (seedF slots 1) f≤276799:=((box_mem slots).mp (hv hf)).2.2 1
 exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hs)
theorem other_rank
  (hv:U≤boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits)
  (hr:r≤6*(finrank Ω U:ℚ)/(92151602049024 * ∏u,((Atlas71.Physical.Revised.limits u:ℚ)+1)))
  (q:LayerData threeSlots (rest orderBoth Atlas71.Physical.Revised.limits)
   (liftSystem (Generic 2) (generic slots Ω) U) 3 r d)
  (p:LayerData fourSlots (rest orderT Atlas71.Physical.Revised.limits)
   (liftSystem (Generic 1) (generic slotsT Ω) U) 4 r e):
  r≤ min 1 (4*p.four.r₁-3*q.three.r₁)*q.three.r₃:=by
 have hn:U≠ ⊥ := by
  intro hz
  have hh:liftSystem (Generic 2) (generic slots Ω) U= ⊥ := by simp[liftSystem,hz]
  apply q.pos
  rw[hh]
  exact bot_unique (enlarge_le (by intro f hf _ _;rw[Submodule.mem_bot] at hf;simp[hf]))
 obtain⟨c,hc,hdiv,hpr⟩:=split_content hn
 let V:=discount U c
 have hV:V≤boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits:=
  fun _ h=>divide_box slots hc (hv h)
 have:=(box_good slots Ω 88021 28892 Atlas71.Physical.Revised.limits).2
 have:Module.Finite Ω V:=Submodule.finiteDimensional_of_le hV
 obtain⟨⟨f,hf⟩,ht⟩:=(general_attain slots (show V≠ ⊥ from discount_ne hn hdiv)).choose
 have he:multiple c V=U:=multiple_discount U hdiv
 have hw:=other_width (d:=d) (e:=e) (r:=r) hc hpr hf ht
  (by rw[he];exact q) (by rw[he];exact p)
 have hc':=other_count hc hf ht hV
 rw[he] at hc'
 have hm:=q.full_rank MonomialOrder.lex (alignBoth.box_le hv)
 have ht':wt (seedF slots 0) f≤3119999:=((box_mem slots).mp (hV hf)).2.2 0
 have hl:((wt (seedF slots 0) f:ℚ)+1)/3120000≤1:=by
  have:(wt (seedF slots 0) f:ℚ)≤3119999:=by exact_mod_cast ht'
  linarith
 change r≤ min 1 (4*ratio e 1-3*ratio d 1)*ratio d 3
 rw[hw,min_eq_right hl]
 refine hr.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity)))
 have hh:=Nat.cast_le (α:=ℚ) |>.mpr hc'
 norm_num[Fin.prod_univ_two,Atlas71.Physical.Revised.limits] at hh ⊢
 linarith only[hh]
end
section
open Iris71.Dual (val)
open Iris71.Certificate (Parameters)
variable{G C:ℕ}{N:Net Ω (Fin 5)}{E:ℚ}
variable{M:ℕ}{tab:Layers (val M)}
local notation "unitC" => Atlas71.Physical.factor
theorem WindowSurvey.otherCross(ss:WindowSurvey N G C E tab){i t j:ℕ}{d f:ℕ→ℕ}
  (hi:i<tab.n)(ht:(t:ℚ)/unitC C=tab.level i)
  (hj:(j:ℚ)/unitC C=tab.level i)
  (q:LayerData threeSlots (rest orderBoth Atlas71.Physical.Revised.limits)
   (liftSystem (Generic 2) (generic slots Ω) (N.V t)) 3 (tab.R i) d)
  (u:LayerData fourSlots (rest orderT Atlas71.Physical.Revised.limits)
   (liftSystem (Generic 1) (generic slotsT Ω) (N.V j)) 4 (tab.R i) f):
  tab.R i≤ min 1 (4*u.four.r₁-3*q.three.r₁)*q.three.r₃:=by
 obtain⟨k,hk,hr⟩:=ss.raw i hi
 have hu (a b:ℕ) (he:(a:ℚ)/unitC C=b/unitC C):a=b:=by
  have h:=congrArg (fun x:ℚ=>x*unitC C) he
  simp only[div_mul_cancel₀ _ ss.scale.fac.ne'] at h
  exact_mod_cast h
 have h₁:=hu j t (hj.trans ht.symm)
 have h₂:=hu k t (hk.trans ht.symm)
 subst j k
 exact other_rank (ss.box t) hr q u
theorem WindowSurvey.otherSynchronized(ss:WindowSurvey N G C E tab){i:ℕ}
  (hi:i<tab.n)(hr:0<tab.R i):
  ∃(t:ℕ) (d f:ℕ→ℕ),t≤N.T∧(t:ℚ)/unitC C=tab.level i ∧
   ∃(q:LayerData threeSlots (rest orderBoth Atlas71.Physical.Revised.limits)
    (liftSystem (Generic 2) (generic slots Ω) (N.V t)) 3 (tab.R i) d)
    (u:LayerData fourSlots (rest orderT Atlas71.Physical.Revised.limits)
    (liftSystem (Generic 1) (generic slotsT Ω) (N.V t)) 4 (tab.R i) f),
    tab.R i≤ min 1 (4*u.four.r₁-3*q.three.r₁)*q.three.r₃:=by
 obtain⟨t,d,ht,he,q⟩:=ss.base.layer i hi hr
 obtain⟨j,f,_,hj,u⟩:=ss.right.layer i hi hr
 have hh:j=t:=by
  have h:=congrArg (fun x:ℚ=>x*unitC C) (hj.trans he.symm)
  simp only[div_mul_cancel₀ _ ss.scale.fac.ne'] at h
  exact_mod_cast h
 subst j
 exact⟨t,d,f,ht,he,q,u,ss.otherCross hi he he q u⟩
end
section
local instance oppositeInf1:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
variable{U V:System}{c f:R}{r:ℚ}{d e:ℕ→ℕ}
theorem opposite_width(hc:c≠0)(hpr:Primitive V)
  (hf:f∈V)(ht:Attains slots V f)
  (hv:V≤boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits)
  (q:LayerData fourSlots (rest orderS Atlas71.Physical.Revised.limits)
   (liftSystem (Generic 1) (generic slotsS Ω) (multiple c V)) 4 r d)
  (p:LayerData fourSlots (rest orderT Atlas71.Physical.Revised.limits)
   (liftSystem (Generic 1) (generic slotsT Ω) (multiple c V)) 4 r e):
  ((wt (seedF slots 0) f:ℚ)+1)/3120000≤ min 1 (1+4*ratio e 1-4*ratio d 1):=by
 obtain⟨a,ha,ha',haj,hai,has⟩:=LayerData.first_width (n:=2) alignS hc hpr hf ht q
 obtain⟨b,hb,hb',hbj,hbi,hbs⟩:=LayerData.first_width (n:=2) alignT hc hpr hf ht p
 have ht₃:=unit4 (E:=fourSlots) (rest orderS Atlas71.Physical.Revised.limits) ha
 have ht₄:=unit4 (E:=fourSlots) (rest orderT Atlas71.Physical.Revised.limits) hb
 have hd:d 0=spaceMass 4 (rest orderS Atlas71.Physical.Revised.limits):=q.volume
 have he:e 0=spaceMass 4 (rest orderT Atlas71.Physical.Revised.limits):=p.volume
 have hi:orderT (.inl 0)=0:=rfl
 have hl:rest orderT Atlas71.Physical.Revised.limits 0=3119999:=rfl
 have hi':orderS (.inl 0)=1:=rfl
 have hl':rest orderS Atlas71.Physical.Revised.limits 0=276799:=rfl
 rw[ha',haj,hai,has 0,hi',hl',←hd] at ht₃
 rw[hb',hbj,hbi,hbs 0,hi,hl,←he] at ht₄
 unfold Atlas71.Multi.normalized at ht₃ ht₄
 unfold ratio
 push_cast at ht₃ ht₄
 rw[mul_div_right_comm] at ht₃ ht₄
 have h₀:(wt (seedF slots 1) f:ℚ)≤276799:=by
  exact_mod_cast (show wt (seedF slots 1) f≤276799 from ((box_mem slots).mp (hv hf)).2.2 1)
 have h₁:(wt (seedF slots 0) f:ℚ)≤3119999:=by
  exact_mod_cast (show wt (seedF slots 0) f≤3119999 from ((box_mem slots).mp (hv hf)).2.2 0)
 exact le_min (by linarith only[h₁]) (by linarith only[ht₃,ht₄,h₀])
theorem opposite_rank
  (hv:U≤boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits)
  (hr:r≤6*(finrank Ω U:ℚ)/(92151602049024 * ∏u,((Atlas71.Physical.Revised.limits u:ℚ)+1)))
  (q:LayerData fourSlots (rest orderS Atlas71.Physical.Revised.limits)
   (liftSystem (Generic 1) (generic slotsS Ω) U) 4 r d)
  (p:LayerData fourSlots (rest orderT Atlas71.Physical.Revised.limits)
   (liftSystem (Generic 1) (generic slotsT Ω) U) 4 r e):
  r≤ min 1 (1+4*p.four.r₁-4*q.four.r₁)*q.four.r₄:=by
 have hn:U≠ ⊥ := by
  intro hz
  have hh:liftSystem (Generic 1) (generic slotsS Ω) U= ⊥ := by simp[liftSystem,hz]
  apply q.pos
  rw[hh]
  exact bot_unique (enlarge_le (by intro f hf _ _;rw[Submodule.mem_bot] at hf;simp[hf]))
 obtain⟨c,hc,hdiv,hpr⟩:=split_content hn
 let V:=discount U c
 have hV:V≤boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits:=
  fun _ h=>divide_box slots hc (hv h)
 have:=(box_good slots Ω 88021 28892 Atlas71.Physical.Revised.limits).2
 have:Module.Finite Ω V:=Submodule.finiteDimensional_of_le hV
 obtain⟨⟨f,hf⟩,ht⟩:=(general_attain slots (show V≠ ⊥ from discount_ne hn hdiv)).choose
 have he:multiple c V=U:=multiple_discount U hdiv
 have hw:=opposite_width (d:=d) (e:=e) (r:=r) hc hpr hf ht hV
  (by rw[he];exact q) (by rw[he];exact p)
 have hc':finrank Ω (multiple c V)≤(wt (seedF slots 0) f+1) *
   finrank (Generic 1) (liftSystem (Generic 1) (generic slotsS Ω) (multiple c V)):=by
  rw[rank_multiple_eq hc,lift_multiple,
   rank_multiple_eq ((map_ne_zero_iff _ (generic_injective slotsS Ω)).mpr hc)]
  have hh:=alignS.rank MonomialOrder.lex ht.2
  rw[Fin.prod_univ_one] at hh
  exact hh
 rw[he] at hc'
 have hm:=q.full_rank MonomialOrder.lex (alignS.box_le hv)
 change r≤ min 1 (1+4*ratio e 1-4*ratio d 1)*ratio d 4
 refine hr.trans (le_trans ?_ (mul_le_mul hw hm (by positivity) (le_trans (by positivity) hw)))
 have hh:=Nat.cast_le (α:=ℚ) |>.mpr hc'
 have hl':rest orderS Atlas71.Physical.Revised.limits 0=276799:=rfl
 rw[Fin.prod_univ_one,hl']
 norm_num[Fin.prod_univ_two,Atlas71.Physical.Revised.limits] at hh ⊢
 linarith only[hh]
end
section
open Iris71.Dual (val)
open Iris71.Certificate (Parameters)
variable{G C:ℕ}{N:Net Ω (Fin 5)}{E:ℚ}
variable{M:ℕ}{tab:Layers (val M)}
local notation "unitC" => Atlas71.Physical.factor
theorem WindowSurvey.oppositeSynchronized(ss:WindowSurvey N G C E tab){i:ℕ}
  (hi:i<tab.n)(hr:0<tab.R i):
  ∃(t:ℕ) (d f:ℕ→ℕ),t≤N.T∧(t:ℚ)/unitC C=tab.level i ∧
   ∃(q:LayerData fourSlots (rest orderS Atlas71.Physical.Revised.limits)
    (liftSystem (Generic 1) (generic slotsS Ω) (N.V t)) 4 (tab.R i) d)
    (u:LayerData fourSlots (rest orderT Atlas71.Physical.Revised.limits)
    (liftSystem (Generic 1) (generic slotsT Ω) (N.V t)) 4 (tab.R i) f),
    tab.R i≤ min 1 (1+4*u.four.r₁-4*q.four.r₁)*q.four.r₄:=by
 obtain⟨t,d,ht,he,q⟩:=ss.left.layer i hi hr
 obtain⟨j,f,_,hj,u⟩:=ss.right.layer i hi hr
 obtain⟨k,hk,hm⟩:=ss.raw i hi
 have hu (a:ℕ) (he':(a:ℚ)/unitC C=tab.level i):a=t:=by
  have h:=congrArg (fun x:ℚ=>x*unitC C) (he'.trans he.symm)
  simp only[div_mul_cancel₀ _ ss.scale.fac.ne'] at h
  exact_mod_cast h
 have h₁:=hu j hj
 have h₂:=hu k hk
 subst j k
 exact⟨t,d,f,ht,he,q,u,opposite_rank (ss.box t) hm q u⟩
end
end
end Iris71.Geo
end
namespace Iris71
namespace Motion
open Finset
structure Together(F:Motion) (mode:ℕ) {m:ℚ}
  (L:Layers m){ι:Type}(I:Finset ι)(w t n:ι→ℚ)(z s c b Q:ℚ):Prop where
 nonneg:∀i∈I,0≤w i
 time:∀i∈I,0≤t i
 price:∀i∈I,F.f*w i≤n i
 layer:∀J⊆I,0<(∑i∈J,w i)→ ∀i<L.n,0<L.R i →
  ∃(P:Residual4 (L.R i)) (U:Residual3 (L.R i)),
   (z<L.level i→ P.atClock (L.level i-z) s c b Q) ∧
   Alignment P mode U ∧
   F.FixedLayer ℕ J w t n (L.R i) (L.level i) U.r₁ U.r₂
theorem Together.source{F:Motion}{mode:ℕ}{m z s c b Q:ℚ}{L:Layers m}
  {ι:Type}{I:Finset ι}{w t n:ι→ℚ}(a:F.Together mode L I w t n z s c b Q):
  F.Source ℕ L I w t n:=by
 refine⟨a.nonneg,a.time,a.price,?_⟩
 intro J hJ hp i hi hR
 obtain⟨_,_,_,_,h⟩:=a.layer J hJ hp i hi hR
 exact h.layer
lemma Alignment.same{R:ℚ}(p:Residual4 R):Alignment p 5 p.toResidual3:=by
 apply Alignment.right
 simp only[add_sub_cancel_right,min_self,one_mul]
 exact p.rank₄
end Motion
end Iris71
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
open Iris71.Dual (val)
open Iris71.Certificate (Parameters)
variable{G C:ℕ}{N:Net Ω (Fin 5)}{E:ℚ}
variable{M:ℕ}{tab:Layers (val M)}
local notation "unitC" => Atlas71.Physical.factor
local instance bothInf:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
def Projection.AtClock(p:Projection)(N:Net Ω (Fin 5))(C:ℕ){μ:ℚ}(rows:Layers μ)
  (z s c b Q:ℚ):Prop:=
 ∀i<rows.n,0<rows.R i→ ∀(j:ℕ) (d:ℕ→ℕ),j≤N.T →
  (j:ℚ)/unitC C=rows.level i →
  ∀hd:LayerData fourSlots (rest p.o Atlas71.Physical.Revised.limits) (liftSystem (Generic 1) p.π (N.V j)) 4 (rows.R i) d,
   z<rows.level i→hd.four.atClock (rows.level i-z) s c b Q
structure Projection.ClockSites(p:Projection) (N:Net Ω (Fin 5)) (C:ℕ) (z s δ b:ℚ) where
 Index:Type
 U:Finset Index
 M:Index→Ideal R
 k:Index→ℕ
 q:Index→ℚ
 ℓ:Index→ℚ
 clock:Clocked N p.π p.D (unitC C)
 gap:0<s
 pos:0<δ
 wide:δ≤ s
 base:0≤b
 anti:∀i∈U, ∀j∈U,p.image (M i)≤p.image (M j)→i=j
 site:∀i∈U, ∀v:ℚ,Site N p.π p.D (unitC C) p.W 4 (p.image (M i))
  (baseTime z b (k i)) (q i) (k i) (childFloor v z s (ℓ i))
 small:∀i∈U,k i≤1
 nonneg:∀i∈U,0≤ℓ i
 capped:∀i∈U,ℓ i≤δ
def Projection.ClockSites.paid{p:Projection}{z s δ b:ℚ}
  (d:p.ClockSites N C z s δ b):ℚ:=
 ∑i∈d.U,share b (d.k i) (d.ℓ i) (d.q i)
structure Projection.PaidClock(p:Projection) (N:Net Ω (Fin 5)) (C:ℕ) {μ:ℚ} (rows:Layers μ)
  (z s δ b Q:ℚ):Prop where
 old:p.AtClock N C rows z s δ b Q
 real:0<Q→ ∃d:p.ClockSites N C z s δ b,Q≤d.paid
def EitherPane(N:Net Ω (Fin 5))(C:ℕ){μ:ℚ}(rows:Layers μ)(z s c b Q:ℚ):Prop:=
 firstProjection.PaidClock N C rows z s c b Q∨secondProjection.PaidClock N C rows z s c b Q
variable{z s c b Q:ℚ}{κ:Type}{I:Finset κ}{w t n:κ→ℚ}{F:Motion}
theorem WindowSurvey.alignBase(ss:WindowSurvey N G C E tab)
  (hp:EitherPane N C tab z s c b Q)
  (h:baseProjection.FixedSource N C F tab I w t n):
  F.Together 3 tab I w t n z s c b Q:=by
 refine⟨h.nonneg,h.time,h.price,?_⟩
 intro J hJ hpos i hi hR
 rcases hp with hp | hp
 · obtain⟨j,d,f,hj,he,q,u,hc⟩:=ss.synchronized hi hR
   exact⟨u.four,q.three,hp.old i hi hR j f hj he u,.base q.three hc,
    h.layer J hJ hpos i hi hR j d hj he q⟩
 · obtain⟨j,d,f,hj,he,q,u,hc⟩:=ss.otherSynchronized hi hR
   exact⟨u.four,q.three,hp.old i hi hR j f hj he u,.base q.three hc,
    h.layer J hJ hpos i hi hR j d hj he q⟩
theorem WindowSurvey.alignLeft(ss:WindowSurvey N G C E tab)
  (hp:EitherPane N C tab z s c b Q)
  (h:firstProjection.lens.FixedSource N C F tab I w t n):
  F.Together 5 tab I w t n z s c b Q:=by
 refine⟨h.nonneg,h.time,h.price,?_⟩
 intro J hJ hpos i hi hR
 rcases hp with hp | hp
 · obtain⟨j,d,hj,he,u⟩:=ss.left.layer i hi hR
   exact⟨u.four,u.four.toResidual3,hp.old i hi hR j d hj he u,.same u.four,
    h.layer J hJ hpos i hi hR j d hj he u⟩
 · obtain⟨j,d,f,hj,he,q,u,hc⟩:=ss.oppositeSynchronized hi hR
   exact⟨u.four,q.four.toResidual3,hp.old i hi hR j f hj he u,.right q.four hc,
    h.layer J hJ hpos i hi hR j d hj he q⟩
theorem WindowSurvey.alignRight(ss:WindowSurvey N G C E tab)
  (hp:EitherPane N C tab z s c b Q)
  (h:secondProjection.lens.FixedSource N C F tab I w t n):
  F.Together 5 tab I w t n z s c b Q:=by
 refine⟨h.nonneg,h.time,h.price,?_⟩
 intro J hJ hpos i hi hR
 rcases hp with hp | hp
 · obtain⟨j,d,f,hj,he,q,u,hc⟩:=ss.reverseSynchronized hi hR
   exact⟨u.four,q.four.toResidual3,hp.old i hi hR j f hj he u,.right q.four hc,
    h.layer J hJ hpos i hi hR j d hj he q⟩
 · obtain⟨j,d,hj,he,u⟩:=ss.right.layer i hi hR
   exact⟨u.four,u.four.toResidual3,hp.old i hi hR j d hj he u,.same u.four,
    h.layer J hJ hpos i hi hR j d hj he u⟩
end Iris71.Geo
end
namespace Iris71
variable{u s r b q δ:ℚ}
lemma charge_surface_clock(hu:0≤u)(hs:0<s)(hδ:0<δ)(hr:0≤r)(hrs:r≤δ)
  (hq:0≤q):
  (r*q)*u*min u s*min u (δ)/δ≤q*u*min u s*min u r:=by
 apply(div_le_iff₀ (hδ)).mpr
 have hd:=le_min hu hs.le
 have h:=mul_le_mul_of_nonneg_left (threshold_min hu (hδ) hr hrs)
  (show 0≤q*u*min u s by positivity)
 linarith only[h]
lemma shift_charge_clock(hu:0≤u)(hs:0<s)(hδ:0<δ)(hb:0≤b):
  u*min u s*min u (δ)/δ ≤
   (u+b)*min (u+b) (s+b)*min (u+b) (δ+b)/(δ+b):=by
 have hc:=hδ
 have hd:=le_min hu hs.le
 have hds:=min_le_right u (δ)
 have hm:min u (δ)*(δ+b)≤(min u (δ)+b)*δ:=by
  linarith only[mul_le_mul_of_nonneg_right hds hb]
 apply(div_le_div_iff₀ hc (by positivity:0<δ+b)).mpr
 rw[min_add_add_right,min_add_add_right]
 have he:=le_min hu hc.le
 rw[mul_assoc,mul_assoc (a:=(u+b)*(min u s+b))]
 gcongr<;>linarith
lemma charge_curve_clock(hu:0≤u)(hs:0<s)(hδ:0<δ)(hr:0≤r)(hrs:r≤δ)
  (hb:0≤b)(hq:0≤q):
  ((r+b)*b*q)*u*min u s*min u (δ)/δ ≤
   q*(u+b)*min (u+b) (s+b)*b*min (u+b) (r+b):=by
 have hc:=hδ
 have h:=mul_le_mul_of_nonneg_left (shift_charge_clock hu hs hδ hb)
  (show 0≤(r+b)*b*q by positivity)
 have hh:=mul_le_mul_of_nonneg_left
  (threshold_min (add_nonneg hu hb) (add_pos_of_pos_of_nonneg hc hb)
   (add_nonneg hr hb) (add_le_add_left hrs b))
  (show 0≤q*(u+b)*min (u+b) (s+b)*b by positivity)
 rw[←mul_div_assoc, ←mul_div_assoc] at h
 apply le_trans (le_of_eq (by ring:_=(r+b)*b*q*(u*min u s*min u (δ))/δ))
 apply h.trans
 apply(div_le_iff₀ (by positivity:0<δ+b)).mpr
 linarith only[hh]
end Iris71
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
section
variable{a b s r z x u y q m δ:ℚ}{j l:ℕ}{d:ℕ→ℕ}
def childBandClock(u s b δ:ℚ):=
 band u (if u≤ s then s else δ) b
def endRunClock(u s b δ:ℚ):=run4 (band u s b) (band u s b*childBandClock u s b δ) (band u s b*childBandClock u s b δ*(b/(u+b)))
def endFeeClock(u s b δ:ℚ):=fee4 (band u s b) (band u s b*childBandClock u s b δ) (band u s b*childBandClock u s b δ*(b/(u+b))) u s
theorem childBandClock_pos(hu:0<u)(hs:0<s)(hδ:0<δ)(hb:0≤b):0<childBandClock u s b δ:=
 band_pos hu (by split;exact hs;exact hδ) hb
theorem end_factorsClock(hu:0<u)(hs:0<s)(hδ:0<δ)(hb:0≤b):
  Factors 4 (endRunClock u s b δ) (endFeeClock u s b δ):=by
 have:=band_pos hu hs hb
 have hd:=childBandClock_pos hu hs hδ hb
 exact run4_pos this.le (mul_pos this hd).le (by positivity) _ _
theorem child_shiftClock(hu:0<u)(hs:0<s)(hδ:0<δ)(hδs:δ≤ s)
  (hx:z-b≤x)(hz:x≤z)(hl:l≤1)(hr:r≤δ):
  Balance 4 (z+u) x (childFloor (z+u) z s r) l (endRunClock u s b δ) (endFeeClock u s b δ):=by
 have hb:0≤b:=by linarith
 have ha:=band_pos hu hs hb
 have hd:=childBandClock_pos hu hs hδ hb
 have hrc:r≤(if u≤ s then s else δ):=by
  split
  · exact hr.trans (hδs)
  exact hr
 refine⟨by linarith,?_,fun _ hj _ hh=>run4_post (by omega:l≤2) le_rfl hj hh⟩
 intro j hj _
 interval_cases j
 · simp only[endRunClock,run4,childFloor,min_eq_right (show z≤z+u by linarith)]
   rw[mul_assoc (band u s b*childBandClock u s b δ) (b/(u+b))]
   exact mul_le_mul_of_nonneg_left (end_bound hu hx hz) (mul_pos ha hd).le
 · simp only[endRunClock,run4,childFloor,mul_assoc]
   exact mul_le_mul_of_nonneg_left (band_bound hu hrc hx hz) ha.le
 · simp only[endRunClock,run4,childFloor,one_mul]
   exact band_bound hu le_rfl hx hz
 simp[endRunClock,run4,childFloor]
variable{σ κ K:Type} [Fintype σ][Fintype κ][Field K]
variable{E:(Fin 3 ⊕ κ) ≃ σ}{A:κ→ℕ}{V:Submodule K (MvPolynomial σ K)}
variable{R:ℚ}
theorem LayerData.stream_terminalClock(p:LayerData E A V 4 R d)(hu:0<u)(hb:0≤b)(s:ℚ)(hδs:δ≤ s):
  stream (endFeeClock u s b δ) 4 (ratio d) =
  if u≤ s then p.four.pre (b/(u+b)) else p.four.post ((s+b)/(u+b)) ((δ+b)/(u+b)) (b/(u+b)):=by
 rw[endFeeClock,stream_four,p.unit]
 simp only[Iris71.Residual4.pre,Iris71.Residual4.post,LayerData.four,LayerData.three]
 split
 next hs=>
  rw[childBandClock,if_pos hs,band,clip_eq (show 0<u+b by positivity) (by linarith only[hs])]
  ring
 next hs=>
  have hcs:=hδs
  simp only[childBandClock,if_neg hs,band,clip,
   min_eq_right (by linarith only[hs]:s+b≤u+b),
   min_eq_right (by linarith only[hs,hcs]:δ+b≤u+b)]
  ring
end
section
variable{σ K τ F ι:Type} [Field K][Field F][Algebra K F][Fintype σ][Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable{J P:Ideal (MvPolynomial τ F)}
variable{D E:Submodule F (MvPolynomial τ F)}
variable{n m r j t:ℕ}
variable{U:Finset ι}{T:ι→JetTest τ F}
variable{v:ℕ→ι→ℚ}{c b:ℕ→ℚ}{d:ℕ→ℕ}
variable{Λ W:ℚ}{N:Net K σ}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{z:ι→ℚ}{low:ι→ℕ→ℚ}
variable{q:ι→ℚ}{k:ι→ℕ}{a x:ℚ}{y:ℕ→ℚ}{l:ℕ}
variable{L:ι→Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable{lim:κ→ℕ}{ℓ:ι→ℚ}
variable[Infinite F]
variable{δ:ℚ}
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
theorem share_cost_clock (k : ℕ) (hk : k ≤ 1) («Z» : ℚ) (hu : 0 < u) (hs : 0 < s) (hδ : 0 < δ) (hb : 0 ≤ B₀)
  (hl:0≤x)(hr:x≤δ)(hq:0≤a):
  share B₀ k x a*u*min u s*min u (δ)/δ ≤
   rise («Z»+u) (baseTime «Z» B₀ k) (childFloor («Z»+u) «Z» s x) a k 4 := by
 interval_cases k
 · simp only[share,baseTime,ite_true]
   rw[curve_rise hu]
   exact Iris71.charge_curve_clock hu.le hs hδ hl hr hb hq
 simp only[share,baseTime,one_ne_zero,ite_false,surface_rise]
 exact Iris71.charge_surface_clock hu.le hs hδ hl hr hq
theorem Clocked.child_bound_clock(hδs:δ≤ s)(H:Clocked N π D Λ)(ht:t≤N.T)
  (p : Stage D (panel N π t) ⊥ 4 d) (he : (t:ℚ)/Λ = «Z»+u)
  (hu:0<u)(hs:0<s)(hδ:0<δ)(hb:0≤B₀)
  (hn:∀i∈U, ∀k∈U,L i≤L k→i=k)
  (hh : ∀ i ∈ U, Site N π D Λ (d 0) 4 (L i) (baseTime «Z» B₀ (k i)) (q i) (k i)
   (childFloor («Z»+u) «Z» s (ℓ i)))
  (hk:∀i∈U,k i≤1)(hl:∀i∈U,0≤ℓ i)(hr:∀i∈U,ℓ i≤δ):
  (∑i∈U,share B₀ (k i) (ℓ i) (q i))*u*min u s*min u (δ)/δ≤ stream (endFeeClock u s B₀ δ) 4 (ratio d):=by
 have hz (i : ι) : «Z»-B₀ ≤ baseTime «Z» B₀ (k i) ∧ baseTime «Z» B₀ (k i) ≤ «Z» := by
  unfold baseTime;split<;>constructor<;>linarith
 have hh':=H.sum ht p he hn hh
  (by
   intro i hi j hj _
   apply(hz i).2.trans
   have:=hl i hi
   interval_cases j<;>simp[childFloor]<;>linarith)
  (by intro i _;exact le_rfl) (end_factorsClock hu hs hδ hb)
  (fun i hi=>child_shiftClock hu hs hδ hδs (hz i).1 (hz i).2 (hk i hi) (hr i hi))
 apply le_trans _ hh'
 rw[div_eq_mul_inv,sum_mul,sum_mul,sum_mul,sum_mul]
 exact sum_le_sum fun i hi=>by
  rw[←div_eq_mul_inv]
  exact share_cost_clock _ (hk _ hi) «Z» hu hs hδ hb (hl i hi) (hr i hi) (hh i hi).nonneg
theorem Clocked.child_layer_clock(H:Clocked N π (paddedBox e F lim) Λ)(ht:t≤N.T)
  (p:LayerData e lim (liftSystem F π (N.V t)) 4 R d)
  (he : (t:ℚ)/Λ = a) (hu : «Z» < a) (hs : 0 < s) (hδ : 0 < δ) (hδs : δ ≤ s) (hb : 0 ≤ B₀)
  (hn:∀i∈U, ∀k∈U,L i≤L k→i=k)
  (hh : ∀ i ∈ U, Site N π (paddedBox e F lim) Λ (d 0) 4 (L i) (baseTime «Z» B₀ (k i))
   (q i) (k i) (childFloor a «Z» s (ℓ i)))
  (hk:∀i∈U,k i≤1)(hl:∀i∈U,0≤ℓ i)(hr:∀i∈U,ℓ i≤δ):
  p.four.atClock (a-«Z») s δ B₀ (∑ i ∈ U, share B₀ (k i) (ℓ i) (q i)) := by
 have ha : (t:ℚ)/Λ = «Z»+(a-«Z») := by rw [he];ring
 have hh':=H.child_bound_clock (ℓ:=ℓ) (k:=k) (q:=q) hδs ht p.stage ha (sub_pos.mpr hu) hs hδ hb hn
  (by simpa only[add_sub_cancel] using hh) hk hl hr
 rw[p.stream_terminalClock (sub_pos.mpr hu) hb s hδs] at hh'
 exact hh'
theorem Clocked.child_cut_clock{ρ:ℚ}{g:MvPolynomial σ K}(hδs:δ≤ s)(H:Clocked N π D Λ)(ht:t≤N.T)
  (p : Stage D E ⊥ 4 d) (he : (t:ℚ)/Λ = «Z»+u)
  (hu:0<u)(hs:0<s)(hδ:0<δ)(hb:0≤B₀)
  (hn:∀i∈U, ∀k∈U,L i≤L k→i=k)
  (hh : ∀ i ∈ U, Site N π D Λ (d 0) 4 (L i) (baseTime «Z» B₀ (k i)) (q i) (k i)
   (childFloor («Z»+u) «Z» s (ℓ i)))
  (hk:∀i∈U,k i≤1)(hl:∀i∈U,0≤ℓ i)(hr:∀i∈U,ℓ i≤δ)
  (hg:g≠0)(hE:E≤discount (panel N π t) (π g))
  (hout:∀i∈U,g∉(L i).comap π)(hcut:CutInside D E ρ):
  (∑i∈U,share B₀ (k i) (ℓ i) (q i))*u*min u s*min u (δ)/δ≤cutStream ρ (endRunClock u s B₀ δ) 4 (ratio d):=by
 have hz (i : ι) : «Z»-B₀ ≤ baseTime «Z» B₀ (k i) ∧ baseTime «Z» B₀ (k i) ≤ «Z» := by
  unfold baseTime;split<;>constructor<;>linarith
 have hh':=H.cut_sum ht p he hn hh
  (by
   intro i hi j hj _
   apply(hz i).2.trans
   have:=hl i hi
   interval_cases j<;>simp[childFloor]<;>linarith)
  (by intro i _;exact le_rfl) (end_factorsClock hu hs hδ hb)
  (fun i hi=>child_shiftClock hu hs hδ hδs (hz i).1 (hz i).2 (hk i hi) (hr i hi)) hg hE hout hcut
 apply le_trans _ hh'
 rw[div_eq_mul_inv,sum_mul,sum_mul,sum_mul,sum_mul]
 exact sum_le_sum fun i hi=>by
  rw[←div_eq_mul_inv]
  exact share_cost_clock _ (hk _ hi) «Z» hu hs hδ hb (hl i hi) (hr i hi) (hh i hi).nonneg
private theorem cut_stream_step{ρ Q:ℚ}
  {W₁:Submodule F (MvPolynomial τ F)}(p:LayerData e lim W₁ 4 R d)
  (hu:0<u)(hs:0<s)(hδ:0<δ)(hδs:δ≤ s)(hb:0≤B₀)
  (hq:Q*u*min u s*min u δ/δ≤cutStream ρ (endRunClock u s B₀ δ) 4 (ratio d)):
  Iris71.ClockStep u s δ B₀ Q ρ (ratio d 1) (ratio d 2) (ratio d 3):=by
 have nn (j:ℕ):0≤ratio d j:=by unfold ratio;positivity
 refine⟨nn 1,nn 2,nn 3,p.four.step₃,p.four.hodge₁,p.four.hodge₂,hq.trans ?_⟩
 have ha:min 1 ((s+B₀)/(u+B₀))=band u s B₀:=by
  by_cases h:u≤ s
  · rw[band,clip_eq (by positivity) (by linarith),
     min_eq_left ((one_le_div (by positivity:0<u+B₀)).mpr (by linarith))]
  · rw[band,clip,min_eq_right (by linarith:s+B₀≤u+B₀),
     min_eq_right ((div_le_one (by positivity:0<u+B₀)).mpr (by linarith))]
 have hd:(if u≤ s then (1:ℚ) else (δ+B₀)/(u+B₀))=childBandClock u s B₀ δ:=by
  unfold childBandClock band
  by_cases h:u≤ s
  · rw[if_pos h,if_pos h,clip_eq (by positivity) (by linarith)]
  · rw[if_neg h,if_neg h,clip,min_eq_right (by linarith:δ+B₀≤u+B₀)]
 have he:=mul_nonneg (mul_nonneg (mul_nonneg (band_pos hu hs hb).le
  (childBandClock_pos hu hs hδ hb).le) (div_nonneg hb (by positivity:0≤u+B₀))) (nn 4)
 rw[ha,hd]
 simp only[cutStream,endRunClock,run4,p.unit]
 linarith only[he]
theorem Clocked.child_discount_clock
  {V:Submodule K (MvPolynomial σ K)}{g:MvPolynomial σ K}{ρ:ℚ}
  (H:Clocked N π (paddedBox e F lim) Λ)(ht:t≤N.T)
  (p:LayerData e lim (liftSystem F π V) 4 R d)
  (he : (t:ℚ)/Λ = a) (hu : «Z» < a) (hs : 0 < s) (hδ : 0 < δ) (hδs : δ ≤ s) (hb : 0 ≤ B₀)
  (hn:∀i∈U, ∀k∈U,L i≤L k→i=k)
  (hh : ∀ i ∈ U, Site N π (paddedBox e F lim) Λ (d 0) 4 (L i) (baseTime «Z» B₀ (k i))
   (q i) (k i) (childFloor a «Z» s (ℓ i)))
  (hk:∀i∈U,k i≤1)(hl:∀i∈U,0≤ℓ i)(hr:∀i∈U,ℓ i≤δ)
  (hg:g≠0)(hsub:V≤discount (N.V t) g)
  (hout:∀i∈U,g∉(L i).comap π)
  (hr₀:0≤ρ)(hr₁:ρ≤1)
  (hfit:∀f∈enlarge (liftSystem F π V),
     (wt (jetF e) f:ℚ)≤ρ*88024∧(wt (idxF e) f:ℚ)≤ρ*28896 ∧
     ∀i,(wt (seedF e i) f:ℚ)≤ρ*((lim i:ℚ)+1)):
  Iris71.ClockStep (a-«Z») s δ B₀ (∑ i ∈ U, share B₀ (k i) (ℓ i) (q i))
   ρ (ratio d 1) (ratio d 2) (ratio d 3)
  := by
 have hu':=sub_pos.mpr hu
 have ha : (t:ℚ)/Λ = «Z»+(a-«Z») := by rw [he];ring
 apply cut_stream_step p hu' hs hδ hδs hb
 exact H.child_cut_clock (ℓ:=ℓ) (k:=k) (q:=q) hδs ht p.stage ha hu' hs hδ hb hn
  (by simpa only[add_sub_cancel] using hh) hk hl hr hg (cut_panel π hsub)
  hout (cut_box e lim hr₀ hr₁ hfit)
end
end Atlas71.Multi
end
noncomputable section
namespace Iris71.Geo
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:Layers μ}
variable{k l:ℕ}
local notation "unitC" => Atlas71.Physical.factor
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
namespace Projection
variable(p:Projection)
variable{ι:Type}{U₀:Finset ι}{M:ι→Ideal R}
variable{f:ι→Bool}{t:ι→ℚ}{d₀:ι→ℕ}
local instance:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
variable{δ:ℚ}
theorem ClockSites.actual
  (d:p.ClockSites N C z s δ b):p.PaidClock N C rows z s δ b d.paid:=by
 refine⟨?_,fun _=>⟨d,le_rfl⟩⟩
 intro i hi hR j a hj he hd hu
 refine d.clock.child_layer_clock (L:=fun i=>p.image (d.M i))
  (q:=d.q) (k:=d.k) (ℓ:=d.ℓ) hj hd he hu d.gap d.pos d.wide d.base
  d.anti ?_ d.small d.nonneg d.capped
 intro i hi
 rw[hd.volume]
 exact d.site i hi _
theorem collect_clock(q:Weigh N G C)(hs:ScaleEq G C E)(hs':0<s)(hδ:0<δ)(hδs:δ≤ s)(hb:0≤b)
  (hF:Focus N p.π fourSlots (rest p.o Atlas71.Physical.Revised.limits) (unitC C) 4 rows)
  (hn:∀i∈U₀, ∀j∈U₀,M i≤M j→i=j)
  (hp:∀i∈U₀,Child (M i) (d₀ i))
  (ht:∀i∈U₀,Later N C (M i) (d₀ i) z s b (t i))
  (hl:∀i∈U₀,0≤t i)(hr:∀i∈U₀,t i≤δ):
  p.PaidClock N C rows z s δ b (∑i∈U₀,p.payment E b (t i) (M i) (d₀ i)):=by
 let pay:p.ClockSites N C z s δ b:=
  ⟨ι,U₀,M,d₀,fun i=>p.cost E (M i) (d₀ i),t,hF.clock,hs',hδ,hδs,hb,
   p.child_compare hn hp,fun i hi=>p.site_child q hs (hp i hi) (ht i hi),
   fun i hi=>(hp i hi).small,hl,hr⟩
 exact ClockSites.actual p pay
end Projection
end Iris71.Geo
end
namespace Iris71.Certificate.Window
section
section
variable{x y r ρ x₀ y₀ m z a T k L g A B D:ℚ}
private theorem agm_pair(x y:ℚ):4*x*y≤(x+y)^2:=by
 linarith only[sq_nonneg (x-y)]
private theorem agm_four{x y z:ℚ}(hx:0≤x)(hy:0≤y)(hz:0≤z):
  256*x*y*z^2≤(x+y+2*z)^4:=by
 have h₁:=mul_le_mul_of_nonneg_right (agm_pair x y) (sq_nonneg (8*z))
 have h₂:=pow_le_pow_left₀ (show 0≤4*(x+y)*(2*z) by positivity) (agm_pair (x+y) (2*z)) 2
 linarith only[h₁,h₂]
private theorem agm_five{x y z:ℚ}(hx:0≤x)(hy:0≤y)(hz:0≤z):
  3125*x*y*z^3≤(x+y+3*z)^5:=by
 have h₁:=mul_nonneg (sq_nonneg (x-y)) (pow_nonneg hz 3)
 have h₂:=mul_nonneg (sq_nonneg (x+y-2*z))
  (show 0≤4*(x+y)^3+76*(x+y)^2*z+648*(x+y)*z^2+243*z^3 by positivity)
 linarith only[h₁,h₂]
lemma triangle(hx:0≤x)(hx':x≤1)(hy:0≤y)(hy':y≤1)
  (h:3*x+y≤4*g)(ha:0≤A)(hb:0≤B):
  A*x+B*y≤ min (A+B) (min (4*g*B+max 0 (A-3*B)) ((4*g*A+max 0 (3*B-A))/3)):=by
 refine le_min ?_ (le_min ?_ ?_)
 · exact add_le_add (mul_le_of_le_one_right ha hx') (mul_le_of_le_one_right hb hy')
 · have hu:=(mul_le_mul_of_nonneg_right (le_max_right 0 (A-3*B)) hx).trans
    (mul_le_of_le_one_right (le_max_left _ _) hx')
   linarith only[hu,mul_le_mul_of_nonneg_right h hb]
 · have hu:=(mul_le_mul_of_nonneg_right (le_max_right 0 (3*B-A)) hy).trans
    (mul_le_of_le_one_right (le_max_left _ _) hy')
   linarith only[hu,mul_le_mul_of_nonneg_right h ha]
lemma square(hx:x≤1)(hy:0≤y)(hy':y≤1)(hg:g≤1)
  (h:4*x+y≤1+4*g)(ha:0≤A)(hb:0≤B):
  A*x+B*y≤B+A*g+max 0 (A-4*B)*min (1-g) (1/4):=by
 rcases le_total x g with h₁|h₁
 · have hp:0≤ min (1-g) (1/4):=le_min (by linarith) (by norm_num)
   linarith only[mul_le_mul_of_nonneg_left h₁ ha,mul_le_of_le_one_right hb hy',
    mul_nonneg (le_max_left 0 (A-4*B)) hp]
 · have hp:x-g≤ min (1-g) (1/4):=le_min (by linarith) (by linarith)
   have hu:=(mul_le_mul_of_nonneg_right (le_max_right 0 (A-4*B)) (sub_nonneg.mpr h₁)).trans
    (mul_le_mul_of_nonneg_left hp (le_max_left _ _))
   linarith only[hu,mul_le_mul_of_nonneg_right h hb]
lemma plane{d:ℕ}(hd:d=2∨d=3)(hX:0<x₀)(hY:0<y₀)
  (hm:0≤ m)(hx:0≤x)(hy:0≤y)(hz:0≤z)
  (hh:m^d*x₀*y₀≤x*y*z^d):
  ((d:ℚ)+2)*m≤ m*x/x₀+m*y/y₀+(d:ℚ)*z:=by
 have hw:m^2*m^d≤(m*x/x₀)*(m*y/y₀)*z^d:=by
  field_simp
  linarith only[mul_le_mul_of_nonneg_left hh (sq_nonneg m)]
 have ha:0≤ m*x/x₀:=by positivity
 have hb:0≤ m*y/y₀:=by positivity
 rcases hd with rfl|rfl
 · norm_num
   by_contra! h
   have ht:=pow_lt_pow_left₀ h (by positivity) (by decide:(4:ℕ)≠0)
   linarith only[ht,hw,agm_four ha hb hz]
 · norm_num
   by_contra! h
   have ht:=pow_lt_pow_left₀ h (by positivity) (by decide:(5:ℕ)≠0)
   linarith only[ht,hw,agm_five ha hb hz]
lemma support{d:ℕ}(hd:d=2∨d=3)(hX:0<x₀)(hY:0<y₀)
  (hm:0≤ m)(hx:0<x)(hy:0≤y)(hr:0≤r)
  (ht:0<T)(hk:0<k)
  (hcost:(max 0 (L-a*(1-x)))^2≤T^2*(x^2-r))
  (hρ:m^d*x₀*y₀≤ρ)(hv:ρ≤x*y*(r/x)^d)
  (ha:(d:ℚ)*motionSlope a T k+T*m/x₀≤2*d*k*A)
  (hb:T*m/y₀≤2*d*k*B):
  2*d*k*(L-a)+((d:ℚ)+2)*T*m≤2*d*k*(A*x+B*y):=by
 have hh:=plane hd hX hY hm hx.le hy (div_nonneg hr hx.le) (hρ.trans hv)
 have hh':=mul_le_mul_of_nonneg_left hh ht.le
 rw[mul_add,mul_add,show T*(m*x/x₀)=T*m/x₀*x by ring,
   show T*(m*y/y₀)=T*m/y₀*y by ring] at hh'
 have h₀:=motion_tangent ht hk.le hx hcost
 linarith only[hh',mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α:=ℚ) d),
  mul_le_mul_of_nonneg_right ha hx.le,mul_le_mul_of_nonneg_right hb hy]
end
end
section
structure Choice(n:ℕ) (W:ℕ→ℚ→ Prop) (priced:ℕ→ Prop)
  (q:ℕ→ℚ)(j g:ℕ):Prop where
 inside:j<n
 adjacent:g=j∨g=j+1
 old:W j (q j)
 good:priced g
 ruled:¬W g (q (j+1))
theorem choose{n:ℕ}{W:ℕ→ℚ→ Prop}{priced:ℕ→ Prop}{q:ℕ→ℚ}
  (hn:0<n)(hw:W 0 (q 0))(h₀:priced 0)
  (advance:∀i,i+1<n→ W i (q i)→priced i→ W i (q (i+1))→priced (i+1))
  (halt:∀i,i+1=n→ W i (q i)→priced i→ ¬W i (q (i+1))):
  ∃j g,Choice n W priced q j g:=by
 classical
 by_contra h
 have step (i:ℕ) (hi:i<n) (a:W i (q i)) (b:priced i):
   W i (q (i+1)):=by
  by_contra hn
  exact h ⟨i,i,hi,Or.inl rfl,a,b,hn⟩
 have reach (i:ℕ) (hi:i<n):W i (q i)∧priced i:=by
  induction i with
  | zero=>exact⟨hw,h₀⟩
  | succ i ih=>
   have lt:i<n:=by omega
   obtain⟨a,b⟩:=ih lt
   have c:=advance i hi a b (step i lt a b)
   refine⟨?_,c⟩
   by_contra hn
   exact h ⟨i,i+1,lt,Or.inr rfl,a,c,hn⟩
 obtain⟨a,b⟩:=reach (n-1) (by omega)
 exact halt (n-1) (by omega) a b (step _ (by omega) a b)
theorem Choice.bound{n j g:ℕ}{W:ℕ→ℚ→ Prop}{priced:ℕ→ Prop}{q:ℕ→ℚ}
  (h:Choice n W priced q j g)
  (down:∀{x y:ℚ},x≤y→ W g y→ W g x)
  {x:ℚ}(hx:W g x):x<q (j+1):=
 lt_of_not_ge (fun hu=>h.ruled (down hu hx))
end
end Iris71.Certificate.Window
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
open Iris71.Certificate
variable{N:Net Ω (Fin 5)}{C G:ℕ}{E m z s c b x y:ℚ}{rows:Layers m}
variable{p:Projection}
local notation "unitC" => Atlas71.Physical.factor
local instance clockInf:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
theorem Projection.AtClock.weaken(hw:p.AtClock N C rows z s c b y)
  (hs:0<s)(hc:0<c)(h:x≤y):p.AtClock N C rows z s c b x:=
 fun i hi hr j d hj he hd hu=>
  (hw i hi hr j d hj he hd hu).weaken (sub_pos.mpr hu) hs hc h
theorem Projection.PaidClock.weaken(hw:p.PaidClock N C rows z s c b y)
  (hs:0<s)(hc:0<c)(h:x≤y):p.PaidClock N C rows z s c b x:=by
 refine⟨hw.old.weaken hs hc h,fun hx=> ?_⟩
 obtain⟨d,hd⟩:=hw.real (hx.trans_le h)
 exact⟨d,h.trans hd⟩
theorem EitherPane.weaken(hw:EitherPane N C rows z s c b y)
  (hs:0<s)(hc:0<c)(h:x≤y):EitherPane N C rows z s c b x:=
 hw.imp (fun a=>a.weaken hs hc h) (fun a=>a.weaken hs hc h)
theorem EitherPane.empty(hs:0<s)(hc:0<c)(hb:0≤b):
  EitherPane N C rows z s c b 0:=
 Or.inl ⟨(fun _ _ _ _ _ _ _ hd hu=> .empty hd.four (sub_pos.mpr hu) hs hc hb),
  fun hq=>(lt_irrefl _ hq).elim⟩
theorem EitherPane.row(hw:EitherPane N C rows z s c b x)
  (hL:Focus N firstProjection.π fourSlots (rest firstProjection.o Atlas71.Physical.Revised.limits) (unitC C) 4 rows)
  (hR:Focus N secondProjection.π fourSlots (rest secondProjection.o Atlas71.Physical.Revised.limits) (unitC C) 4 rows)
  (i:ℕ)(hi:i<rows.n)(hr:0<rows.R i)(hu:z<rows.level i):
  ∃P:Residual4 (rows.R i),P.atClock (rows.level i-z) s c b x:=by
 rcases hw with hw|hw
 · obtain⟨j,d,hj,he,hd⟩:=hL.layer i hi hr
   exact⟨hd.four,hw.old i hi hr j d hj he hd hu⟩
 obtain⟨j,d,hj,he,hd⟩:=hR.layer i hi hr
 exact⟨hd.four,hw.old i hi hr j d hj he hd hu⟩
def PaneWindow(N:Net Ω (Fin 5))(C:ℕ){m:ℚ}(rows:Layers m)(z b:ℚ)
  (s c:ℕ→ℚ)(i:ℕ)(x:ℚ):=EitherPane N C rows z (s i) (c i) b x
variable{qs gap cap:ℕ→ℚ}{n j g:ℕ}{priced:ℕ→ Prop}
theorem selectWindow(hn:0<n)(h₀:qs 0=0)
  (hg:0<gap 0)(hc:0<cap 0)(hb:0≤b)(hfirst:priced 0)
  (advance:∀i,i+1<n→EitherPane N C rows z (gap i) (cap i) b (qs i)→priced i →
   EitherPane N C rows z (gap i) (cap i) b (qs (i+1))→priced (i+1))
  (halt:∀i,i+1=n→EitherPane N C rows z (gap i) (cap i) b (qs i)→priced i →
   ¬EitherPane N C rows z (gap i) (cap i) b (qs (i+1))):
  ∃i k,Window.Choice n (PaneWindow N C rows z b gap cap) priced qs i k:=
 Window.choose hn (by rw[h₀];exact EitherPane.empty hg hc hb) hfirst advance halt
theorem window_payments{ι:Type}{U:Finset ι}{M:ι→Ideal R}
  {d:ι→ℕ}{t:ι→ℚ}
  (h:Window.Choice n (PaneWindow N C rows z b gap cap) priced qs j g)
  (hpane:p=firstProjection∨p=secondProjection)
  (hF:Focus N p.π fourSlots (rest p.o Atlas71.Physical.Revised.limits) (unitC C) 4 rows)
  (q:Weigh N G C)(hs:ScaleEq G C E)(hsg:0<gap g)
  (hcg:0<cap g)(hcs:cap g≤gap g)(hb:0≤b)
  (hmon:cap j≤cap g)
  (hn:∀i∈U, ∀k∈U,M i≤M k→i=k)
  (hp:∀i∈U,Child (M i) (d i))
  (ht:∀i∈U,Later N C (M i) (d i) z (gap g) b (t i))
  (hl:∀i∈U,0≤t i)(hr:∀i∈U,t i≤cap j):
  (∑i∈U,p.payment E b (t i) (M i) (d i))<qs (j+1):=by
 have hw:=p.collect_clock q hs hsg hcg hcs hb hF hn hp ht hl (fun i hi=>(hr i hi).trans hmon)
 apply h.bound (fun {_ _} h₁ h₂=>EitherPane.weaken h₂ hsg hcg h₁)
 rcases hpane with rfl|rfl
 · exact Or.inl hw
 exact Or.inr hw
end Iris71.Geo
end
namespace Iris71.Residual4
variable{R u s b Q q ρ x p p₂ p₃ δ:ℚ}(P:Residual4 R)
theorem clock_cap(hP:P.atClock u s δ b Q)(hs:0<s)(hδ:0<δ)(hδs:δ≤ s)
  (hb:0<b)(hq:0<q)(hQ:q≤Q)(hρ:0≤ρ)(hR:ρ<R)
  (hx:s≤x)(hu:x<u)(hp:0≤p)
  (h₂:p₂^3≤p^2*ρ)(h₃:p₃^3≤p*ρ^2)
  (ht:postBound ((s+b)/(x+b)) ((δ+b)/(x+b)) (b/(x+b)) p p₂ p₃ ρ ≤
   q*x*s):P.r₁<p:=by
 by_contra! hle
 have hsu:=hx.trans_lt hu
 have hx':=hs.trans_le hx
 have hu':=hx'.trans hu
 have hc:=hδ
 have hd:=(hδs).trans hx
 unfold atClock at hP
 rw[min_eq_right hsu.le,min_eq_right (hd.trans hu.le),ite_eq_right hsu.not_ge] at hP
 have hxb:0<x+b:=by positivity
 have ha:(s+b)/(x+b)≤1:=(div_le_one hxb).mpr (by gcongr)
 have hd':(δ+b)/(x+b)≤1:=(div_le_one hxb).mpr (by gcongr)
 have hy:b/(x+b)≤1:=(div_le_one hxb).mpr (by linarith)
 have hra:=P.post_bound (a:=(s+b)/(x+b)) (d:=(δ+b)/(x+b)) (y:=b/(x+b))
  hρ hR hp hle h₂ h₃ (by positivity) ha (by positivity) hd'
  (by positivity) hy
 have hm:P.post ((s+b)/(u+b)) ((δ+b)/(u+b)) (b/(u+b)) ≤
   P.post ((s+b)/(x+b)) ((δ+b)/(x+b)) (b/(x+b)):=by
  have h₁:=sub_nonneg.mpr P.step₂
  have h₂':=sub_nonneg.mpr P.step₃
  have h₃':=sub_nonneg.mpr P.step₄
  unfold post
  gcongr
 apply(hP.trans (hm.trans (hra.trans ht))).not_gt
 calc
  q*x*s<q*u*s:=by gcongr
  _≤Q*u*s:=by gcongr
  _=Q*u*s*δ/δ:=by field_simp
end Iris71.Residual4
namespace Iris71.Certificate
section
open Residual4
variable{n S s δ b v r x p p₂ p₃ i:ℕ}{R u Q:ℚ}
def clockTest(n S s δ b v r x p p₂ p₃ i:ℕ):Prop:=
 let D:=x+b
 let A:=s+b
 let E:=δ+b
 s≤x∧p₂^3*n≤p^2*i*S∧p₃^3*n^2≤p*i^2*S^2 ∧
  r*S^2*n*D^3≤v*x*s*n*D^3+r*S*n*((x-s)*p*D^2+A*(x-δ)*p₂*D +
   A*E*x*p₃)+r*S^2*A*E*b*i
instance:Decidable (clockTest n S s δ b v r x p p₂ p₃ i):=by
 unfold clockTest
 infer_instance
private theorem clock_algebra{n S s b v r x p p₂ p₃ i d:ℚ}
  (hn:0<n)(hS:0<S)(hr:0<r)(hD:0<x+b)
  (h:r*S^2*n*(x+b)^3≤v*x*s*n*(x+b)^3 +
   r*S*n*((x-s)*p*(x+b)^2+(s+b)*(x-d)*p₂*(x+b)+(s+b)*(d+b)*x*p₃) +
   r*S^2*(s+b)*(d+b)*b*i):
  postBound ((s+b)/(x+b)) ((d+b)/(x+b)) (b/(x+b)) (p/S) (p₂/S) (p₃/S) (i/n) ≤
   v/r*(x/S)*(s/S):=by
 unfold postBound
 field_simp
 linarith only[h]
theorem clockTest.bound(hδs:δ≤ s)(hn:0<n)(hS:S=100000000)(hr:0<r)(hb:0<b)
  (h:clockTest n S s δ b v r x p p₂ p₃ i):
  rat S s≤rat S x ∧
  rat S p₂^3≤rat S p^2*strip n i ∧
  rat S p₃^3≤rat S p*strip n i^2 ∧
  postBound ((rat S s+rat S b)/(rat S x+rat S b))
   ((rat S δ+rat S b)/(rat S x+rat S b)) (rat S b/(rat S x+rat S b))
   (rat S p) (rat S p₂) (rat S p₃) (strip n i)≤rat r v*rat S x*rat S s:=by
 obtain⟨hx,h₂,h₃,ht⟩:=h
 have hS₀:0<S:=by omega
 have hS':0<(S:ℚ):=by exact_mod_cast hS₀
 have hn':0<(n:ℚ):=by exact_mod_cast hn
 have hr':0<(r:ℚ):=by exact_mod_cast hr
 have hb':0<(b:ℚ):=by exact_mod_cast hb
 refine⟨(rat_le hS₀).mpr hx,?_,?_,?_⟩
 · have ht':(p₂:ℚ)^3*n≤(p:ℚ)^2*i*S:=by exact_mod_cast h₂
   unfold rat strip
   field_simp
   linarith only[ht']
 · have ht':(p₃:ℚ)^3*n^2≤(p:ℚ)*i^2*S^2:=by exact_mod_cast h₃
   unfold rat strip
   field_simp
   linarith only[ht']
 · have hd:δ≤x:=hδs.trans hx
   unfold rat strip
   rw[←add_div,←add_div,←add_div,div_div_div_cancel_right₀ hS'.ne',
    div_div_div_cancel_right₀ hS'.ne',div_div_div_cancel_right₀ hS'.ne']
   apply clock_algebra hn' hS' hr' (by positivity)
   rw[←Nat.cast_sub hx,←Nat.cast_sub hd]
   exact_mod_cast ht
theorem clockTest.sound(hδ:0<δ)(hδs:δ≤ s)(hn:0<n)(hS:S=100000000)(hs:0<s)(hδ:0<δ)(hδs:δ≤ s)
  (hb:0<b)(hr:0<r)(hv:0<v)
  (h:clockTest n S s δ b v r x p p₂ p₃ i)
  {P:Residual4 R}(hP:P.atClock u (rat S s) (rat S δ) (rat S b) Q)
  (hQ:rat r v≤Q)(hR:strip n i<R)(hu:rat S x<u):
  P.r₁<rat S p:=by
 have hS₀:0<S:=by omega
 obtain⟨hx,h₂,h₃,ht⟩:=clockTest.bound hδs hn hS hr hb h
 exact P.clock_cap hP (rat_pos hS₀ hs) (rat_pos hS₀ hδ) ((rat_le hS₀).mpr hδs) (rat_pos hS₀ hb) (rat_pos hr hv)
  hQ (strip_nonneg n i) hR hx hu (rat_nonneg _ _) h₂ h₃ ht
end
section
variable {mode n S t s δ b v r z a T «X» p p₂ p₃ u l f i : ℕ}
variable{R Q w:ℚ}{P:Residual4 R}{U:Residual3 R}
def timedLimit (n S t s δ b v r «X» p p₂ p₃ i : ℕ) : Bool :=
 decide (S ≤ p ∨ t ≤ «X» ∧ 0 < v ∧ clockTest n S s δ b v r («X»-t) p p₂ p₃ i)
theorem timedLimit.sound(hn:0<n)(hS:S=100000000)(hs:0<s)(hδ:0<δ)(hδs:δ≤ s)
  (hb:0<b)(hr:0<r)
  (h : timedLimit n S t s δ b v r «X» p p₂ p₃ i = true)
  (hP:rat S t<w→ P.atClock (w-rat S t) (rat S s) (rat S δ) (rat S b) Q)
  (hQ : rat r v ≤ Q) (hR : strip n i < R) (hw : rat S «X» < w) :
  P.r₁≤rat S p:=by
 have hS₀:0<S:=by omega
 unfold timedLimit at h
 rcases of_decide_eq_true h with hp | ⟨ht,hv,hc⟩
 · exact P.bound.trans ((one_le_div (by exact_mod_cast hS₀:0<(S:ℚ))).mpr
    (by exact_mod_cast hp))
 have htw:rat S t<w:=((rat_le hS₀).mpr ht).trans_lt hw
 exact(clockTest.sound hδ hδs hn hS hs hδ hδs hb hr hv hc (hP htw) hQ hR
  (by rw[rat_sub ht];linarith only[hw])).le
def timedGTest (n S t s δ b v r z a T «X» p p₂ p₃ u l f i : ℕ) : Bool :=
 decide (z ≤ «X») && timedLimit n S t s δ b v r «X» p p₂ p₃ i &&
  motionGTest n S a T («X»-z) p u l f i
def timedHTest (n S t s δ b v r z a T «X» p p₂ p₃ u l i : ℕ) : Bool :=
 decide (z ≤ «X») && timedLimit n S t s δ b v r «X» p p₂ p₃ i &&
  motionHTest n S a T («X»-z) p u l i
theorem timedGTest.sound(hn:0<n)(hS:S=100000000)(hs:0<s)(hδ:0<δ)(hδs:δ≤ s)
  (hb:0<b)(hr:0<r)
  (h : timedGTest n S t s δ b v r z a T «X» p p₂ p₃ u l f i = true)
  (hP:rat S t<w→ P.atClock (w-rat S t) (rat S s) (rat S δ) (rat S b) Q)
  (hQ:rat r v≤Q)(hR:strip n i<R)
  (hlink:R≤ min 1 (4*P.r₁-3*U.r₁)*U.r₃)
  (hcost:(max 0 (w-rat S z-rat S a*(1-U.r₁)))^2 ≤
   (rat S T)^2*(U.r₁^2-U.r₂)):
  w ≤ rat S «X» := by
 by_contra! hw
 simp only[timedGTest,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hz,hp⟩,hm⟩:=h
 have hS₀:0<S:=by omega
 have hR₀:=(strip_nonneg n i).trans_lt hR
 have hcap:=timedLimit.sound hn hS hs hδ hδs hb hr hp hP hQ hR hw
 let y:=min 1 (4*P.r₁-3*U.r₁)
 have hy:0<y:=pos_of_mul_pos_left (hR₀.trans_le hlink) (U.pos₃ hR₀).le
 have hy₁:y≤1:=min_le_left ..
 have ha:3*U.r₁+y≤4*rat S p:=by
  have hd:y≤4*P.r₁-3*U.r₁:=min_le_right ..
  linarith only[hd,hcap]
 have hvol:U.r₁*R≤y*U.r₂^2:=by
  calc
   U.r₁*R≤U.r₁*(y*U.r₃):=mul_le_mul_of_nonneg_left hlink (U.pos₁ hR₀).le
   _=y*(U.r₁*U.r₃):=by ring
   _≤y*U.r₂^2:=mul_le_mul_of_nonneg_left U.hodge₂ hy.le
 have hlt:=motionGTest.sound hS₀ hn hm hR (U.pos₁ hR₀) hy (U.pos₂ hR₀).le
  hy₁ ha hvol hcost
 rw[rat_sub hz] at hlt
 linarith only[hlt,hw]
theorem timedHTest.sound(hn:0<n)(hS:S=100000000)(hs:0<s)(hδ:0<δ)(hδs:δ≤ s)
  (hb:0<b)(hr:0<r)
  (h : timedHTest n S t s δ b v r z a T «X» p p₂ p₃ u l i = true)
  (hP:rat S t<w→ P.atClock (w-rat S t) (rat S s) (rat S δ) (rat S b) Q)
  (hQ:rat r v≤Q)(hR:strip n i<R)
  (hcost:(max 0 (w-rat S z-rat S a*(1-P.r₁)))^2 ≤
   (rat S T)^2*(P.r₁^2-P.r₂)):
  w ≤ rat S «X» := by
 by_contra! hw
 simp only[timedHTest,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hz,hp⟩,hm⟩:=h
 have hS₀:0<S:=by omega
 have hR₀:=(strip_nonneg n i).trans_lt hR
 have hcap:=timedLimit.sound hn hS hs hδ hδs hb hr hp hP hQ hR hw
 have hlt:=motionHTest.sound hS₀ hn hm hR (P.toResidual3.pos₁ hR₀)
  (P.toResidual3.pos₂ hR₀).le hcap (P.rank₂ hR₀) hcost
 rw[rat_sub hz] at hlt
 linarith only[hlt,hw]
def timedJTest (n S t s δ b v r z a T «X» p p₂ p₃ u l f i : ℕ) : Bool :=
 decide (z ≤ «X») && timedLimit n S t s δ b v r «X» p p₂ p₃ i &&
  motionJTest n S a T («X»-z) p u l f i
theorem timedJTest.sound{V:Residual4 R}(hn:0<n)(hS:S=100000000)(hs:0<s)(hδ:0<δ)(hδs:δ≤ s)
  (hb:0<b)(hr:0<r)
  (h : timedJTest n S t s δ b v r z a T «X» p p₂ p₃ u l f i = true)
  (hP:rat S t<w→ P.atClock (w-rat S t) (rat S s) (rat S δ) (rat S b) Q)
  (hQ:rat r v≤Q)(hR:strip n i<R)
  (hlink:R≤ min 1 (1+4*P.r₁-4*V.r₁)*V.r₄)
  (hcost:(max 0 (w-rat S z-rat S a*(1-V.r₁)))^2 ≤
   (rat S T)^2*(V.r₁^2-V.r₂)):
  w ≤ rat S «X» := by
 by_contra! hw
 simp only[timedJTest,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hz,hp⟩,hm⟩:=h
 have hS₀:0<S:=by omega
 have hR₀:=(strip_nonneg n i).trans_lt hR
 have hcap:=timedLimit.sound hn hS hs hδ hδs hb hr hp hP hQ hR hw
 let y:=min 1 (1+4*P.r₁-4*V.r₁)
 have hy:0<y:=pos_of_mul_pos_left (hR₀.trans_le hlink) (hR₀.le.trans V.rank₄)
 have hy₁:y≤1:=min_le_left ..
 have ha:4*V.r₁+y≤1+4*rat S p:=by
  have hd:y≤1+4*P.r₁-4*V.r₁:=min_le_right ..
  linarith only[hd,hcap]
 have h₁:=V.toResidual3.pos₁ hR₀
 have h₂:=V.toResidual3.pos₂ hR₀
 have h₃:=V.toResidual3.pos₃ hR₀
 have hvol:V.r₁^2*R≤y*V.r₂^3:=by
  calc
   _≤V.r₁^2*(y*V.r₄):=mul_le_mul_of_nonneg_left hlink (sq_nonneg _)
   _=y*(V.r₁^2*V.r₄):=by ring
   _≤y*V.r₂^3:=by
    apply mul_le_mul_of_nonneg_left _ hy.le
    apply le_of_mul_le_mul_left _ h₂
    calc
     _=V.r₁^2*(V.r₂*V.r₄):=by ring
     _≤V.r₁^2*V.r₃^2:=mul_le_mul_of_nonneg_left V.hodge₃ (sq_nonneg _)
     _=(V.r₁*V.r₃)^2:=by ring
     _≤(V.r₂^2)^2:=pow_le_pow_left₀ (mul_nonneg h₁.le h₃.le) V.hodge₂ _
     _=_:=by ring
 have hlt:=motionJTest.sound hS₀ hn hm hR h₁ hy h₂.le hy₁ ha hvol hcost
 rw[rat_sub hz] at hlt
 linarith only[hlt,hw]
def timedTest (mode n S t s δ b v r z a T «X» p p₂ p₃ u l f i : ℕ) : Bool :=
 if mode = 3 then timedGTest n S t s δ b v r z a T «X» p p₂ p₃ u l f i
 else if mode = 4 then timedHTest n S t s δ b v r z a T «X» p p₂ p₃ u l i
 else timedJTest n S t s δ b v r z a T «X» p p₂ p₃ u l f i
theorem timedTest.sound{a₀ z₀:ℚ}
  (hn:0<n)(hS:S=100000000)(hs:0<s)(hδ:0<δ)(hδs:δ≤ s)(hb:0<b)(hr:0<r)
  (h : timedTest mode n S t s δ b v r z a T «X» p p₂ p₃ u l f i = true)
  (hP:rat S t<w→ P.atClock (w-rat S t) (rat S s) (rat S δ) (rat S b) Q)
  (hQ:rat r v≤Q)(hR:strip n i<R)
  (hlink:Motion.Alignment P mode U)
  (ha:a₀≤rat S a)(hz:z₀≤rat S z)
  (hcost:(max 0 (w-z₀-a₀*(1-U.r₁)))^2≤(rat S T)^2*(U.r₁^2-U.r₂)):
  w ≤ rat S «X» := by
 have hc:(max 0 (w-rat S z-rat S a*(1-U.r₁)))^2≤(rat S T)^2*(U.r₁^2-U.r₂):=by
  exact le_trans (pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl
   (sub_le_sub (sub_le_sub_left hz _) (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr U.bound)))) 2)
   hcost
 cases hlink with
 | base V hv=>exact timedGTest.sound hn hS hs hδ hδs hb hr h hP hQ hR hv hc
 | left=>exact timedHTest.sound hn hS hs hδ hδs hb hr h hP hQ hR hc
 | right V hv=>exact timedJTest.sound hn hS hs hδ hδs hb hr h hP hQ hR hv hc
end
end Iris71.Certificate
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Certificate (rat rat_nonneg)
open Iris71.Certificate.Corridor
open scoped Classical
local notation "unitC" => Atlas71.Physical.factor
local instance selInf:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
variable{M C G:ℕ}{N:Net Ω (Fin 5)}{E:ℚ}{rows:Layers (value M)}
variable{r i j:Bin}{l:List Bin}{p:Projection}
def Active(N:Net Ω (Fin 5))(C:ℕ){M:ℕ}(rows:Layers (value M))(r:Bin)(q:ℕ):=
 EitherPane N C rows (value 215000) (value r.gap) (value (r.stop-215000))
  (value 170000) (rat 200 q)
def Prices(f:ℕ)(bins:List Bin)(k b:ℕ):Prop:=
 (k=1024∧b=f)∨ ∃r∈bins,0<r.k∧k=r.k∧b=r.fee
structure Located(N:Net Ω (Fin 5)) (C:ℕ) {M:ℕ} (rows:Layers (value M))
  (fees:ℕ→ℕ→ Prop)(bins:List Bin)(i j:Bin):Prop where
 row:i∈bins
 chosen:j∈bins
 valid:i.check=true
 valid':j.check=true
 gap:i.gap≤j.gap
 stop:i.stop≤j.stop
 adjacent:i=j∨i.hi=j.lo
 lower:Active N C rows i i.lo
 good:Ticketed rows fees j.gap
 upper:¬Active N C rows j i.hi
lemma clock_range(h:i.check=true):0<value i.gap ∧
  0<value (i.stop-215000)∧value (i.stop-215000)≤value 5196000 ∧
  value 5196000≤value i.gap:=by
 simp only[Bin.check,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨_,h₁,h₂,h₃⟩,_⟩:=h
 exact⟨Dual.val_pos (by omega),Dual.val_pos (by omega),Dual.val_le.mpr (by omega),Dual.val_le.mpr h₃⟩
lemma Active.witness(ha:Active N C rows r r.hi)(hr:r.check=true)
  (hL:Focus N firstProjection.π fourSlots (rest firstProjection.o Atlas71.Physical.Revised.limits) (unitC C) 4 rows)
  (hR:Focus N secondProjection.π fourSlots (rest secondProjection.o Atlas71.Physical.Revised.limits) (unitC C) 4 rows):
  Witness rows r:=by
 exact EitherPane.row ha hL hR
theorem locate{f:ℕ}(first:r.first M f=true)(rt:Route M r l)
  (hL:Focus N firstProjection.π fourSlots (rest firstProjection.o Atlas71.Physical.Revised.limits) (unitC C) 4 rows)
  (hR:Focus N secondProjection.π fourSlots (rest secondProjection.o Atlas71.Physical.Revised.limits) (unitC C) 4 rows):
  ∃i j,Located N C rows (Prices f (r::l)) (r::l) i j:=by
 have all (a:Bin) (ha:a∈r::l):a.check=true:=by
  clear first
  induction rt with
  | last u ht=>
   obtain rfl:=List.mem_singleton.mp ha
   exact((Bool.and_eq_true _ _).mp ht).1
  | step u v l ht _ ih=>
   rcases List.mem_cons.mp ha with rfl|ha
   · exact((Bool.and_eq_true _ _).mp ht).1
   exact ih ha
 have init:Active N C rows r r.lo:=by
  obtain⟨hs,hc,_⟩:=clock_range (all r (by simp))
  have hl:r.lo=0:=by
   simp only[Bin.first,decide_eq_true_eq] at first
   exact first.1
  unfold Active
  rw[hl,show rat 200 0=0 by norm_num[rat]]
  exact EitherPane.empty hs hc (Dual.val_nn _)
 obtain⟨i,hi,j,hj,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩:=rt.select (A:=Active N C rows)
  (fees:=Prices f (r::l)) (fun a ha q=>q.witness (all a ha) hL hR)
  (fun a ha hk=>Or.inr ⟨a,ha,hk,rfl,rfl⟩) init
  ⟨1024,f,Or.inl ⟨rfl,rfl⟩,Iris71.Certificate.Corridor.start rows first⟩
 exact⟨i,j,hi,hj,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
theorem Located.payment{fees:ℕ→ℕ→ Prop}(h:Located N C rows fees l i j)
  {ι:Type}{U:Finset ι}{F:ι→Ideal R}{d:ι→ℕ}{t:ι→ℚ}
  (hpane:p=firstProjection∨p=secondProjection)
  (hF:Focus N p.π fourSlots (rest p.o Atlas71.Physical.Revised.limits) (unitC C) 4 rows)
  (q:Weigh N G C)(hs:ScaleEq G C E)
  (hn:∀a∈U, ∀k∈U,F a≤F k→a=k)
  (hp:∀a∈U,Child (F a) (d a))
  (ht:∀a∈U,Later N C (F a) (d a) (value 215000) (value j.gap) (value 170000) (t a))
  (hl:∀a∈U,0≤t a)(hr:∀a∈U,t a≤value (i.stop-215000)):
  (∑a∈U,p.payment E (value 170000) (t a) (F a) (d a))<rat 200 i.hi:=by
 obtain⟨hg,hc,h₁,h₂⟩:=clock_range h.valid'
 have hmon:value (i.stop-215000)≤value (j.stop-215000):=
  Dual.val_le.mpr (Nat.sub_le_sub_right h.stop _)
 have hw:=p.collect_clock q hs hg hc (h₁.trans h₂) (Dual.val_nn _) hF hn hp ht hl
  (fun a ha=>(hr a ha).trans hmon)
 by_contra! hu
 apply h.upper
 have hu':=hw.weaken hg hc hu
 rcases hpane with rfl|rfl
 · exact Or.inl hu'
 exact Or.inr hu'
end Iris71.Geo
end
namespace Iris71.Certificate.Corridor
section
open Finset
section
structure Block where
 len:ℕ
 cost:ℕ
def blockSum(f:ℕ→ℕ)(z n:ℕ):=sumN n (fun i=>f (z+i))
def covered(f:ℕ→ℕ):ℕ→ List Block→Bool
 | _,[]=>true
 | z,b::t=>decide (blockSum f z b.len=b.cost) && covered f (z+b.len) t
def length:List Block→ℕ
 | []=>0
 | b::t=>b.len+length t
def invoice(v:ℕ):List Block→ℕ
 | []=>0
 | b::t=>min (v*b.len) b.cost+invoice v t
theorem block_bound{f:ℕ→ℕ}{bs:List Block}{z:ℕ}(v:ℕ)
  (h:covered f z bs=true):
  (∑i∈range (length bs),min v (f (z+i)))≤ invoice v bs:=by
 induction bs generalizing z with
 | nil=>simp[length,invoice]
 | cons b t ih=>
  simp only[covered,Bool.and_eq_true,decide_eq_true_eq] at h
  rw[length,invoice,sum_range_add]
  refine Nat.add_le_add (le_min ?_ ?_) ?_
  · exact(sum_le_sum (s:=range b.len) (g:=fun _=>v)
     (fun i _=>min_le_left _ _)).trans (by simp[Nat.mul_comm])
  · rw[←h.1,blockSum,sumN_eq]
    exact sum_le_sum fun i _=>min_le_right ..
  · simpa only[Nat.add_assoc] using ih h.2
def denominator:ℕ:=92151602049024*3120000*276800
structure Shape where
 u:ℕ
 v:ℕ
 a:ℕ
 b:ℕ
def Shape.fits(p:Shape)(n:ℕ):Bool:=
 decide (n*p.u≤88021∧n*p.v≤28892∧n*p.a≤3119999∧n*p.b≤276799)
def boxes(d w:ℕ):ℕ:=
 let j:=(w+1)/2
 let k:=(d+1)/2
 if 2*j≤d then (j+1)^2*(d-j+1) else 2*(k+1)^2*(d+1-k+1)
def Shape.room(p:Shape)(n:ℕ):ℕ:=
 boxes (88021-n*p.u) (28892-n*p.v)*((3119999-n*p.a+1)*(276799-n*p.b+1))
def Shape.cell(p:Shape)(i:ℕ):=6144*p.room (i+1)
def Shape.sound(p:Shape)(t:List Block):Bool:=
 (!p.fits (length t+1)) && covered p.cell 0 t
def billed(t:List Block)(w:ℕ)(fees:List (ℕ×ℕ)):Bool:=
 fees.all fun q=>decide (100000000*w*invoice (q.1*denominator) t <
  1024*q.2*3*88024*denominator)
def Licensed(p:Shape)(w:ℕ)(fees:List (ℕ×ℕ)):Prop:=
 ∃n,p.fits (n+1)=false∧ ∀k f,(k,f)∈fees →
  100000000*w*sumN n (fun i=>min (k*denominator) (6144*p.room (i+1))) <
   1024*f*3*88024*denominator
theorem license{p:Shape}{t:List Block}{w:ℕ}{fees:List (ℕ×ℕ)}
  (hs:p.sound t=true)(h:billed t w fees=true):Licensed p w fees:=by
 simp only[Shape.sound,Bool.and_eq_true,Bool.not_eq_true'] at hs
 refine⟨length t,hs.1, ?_⟩
 intro k f hk
 have h₀:=of_decide_eq_true (List.all_eq_true.mp h (k,f) hk)
 have hv:=block_bound (k*denominator) hs.2
 simp only[Nat.zero_add,Shape.cell] at hv
 rw[sumN_eq]
 exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hv) h₀
def Shape.bump(n:ℕ):ℕ:=if 6500≤n then n-2 else 0
def Shape.fastFits(p:Shape)(n:ℕ):Bool:=
 decide (n*p.u+Shape.bump n≤88021∧n*p.v+Shape.bump n≤28892 ∧
  n*p.a≤3119999∧n*p.b≤276799)
def Shape.fastRoom(p:Shape)(n:ℕ):ℕ:=
 boxes (88021-n*p.u-Shape.bump n) (28892-n*p.v-Shape.bump n) *
  ((3119999-n*p.a+1)*(276799-n*p.b+1))
def Shape.fastCell(p:Shape)(i:ℕ):=6144*p.fastRoom (i+1)
def Shape.fastSound(p:Shape)(t:List Block):Bool:=
 (!p.fastFits (length t+1)) && covered p.fastCell 0 t
def EnhancedLicensed(p:Shape)(w:ℕ)(fees:List (ℕ×ℕ)):Prop:=
 ∃n,p.fastFits (n+1)=false∧ ∀k f,(k,f)∈fees →
  100000000*w*sumN n (fun i=>min (k*denominator) (6144*p.fastRoom (i+1))) <
   1024*f*3*88024*denominator
theorem fastLicense{p:Shape}{t:List Block}{w:ℕ}{fees:List (ℕ×ℕ)}
  (hs:p.fastSound t=true)(h:billed t w fees=true):EnhancedLicensed p w fees:=by
 simp only[Shape.fastSound,Bool.and_eq_true,Bool.not_eq_true'] at hs
 refine⟨length t,hs.1, ?_⟩
 intro k f hk
 have h₀:=of_decide_eq_true (List.all_eq_true.mp h (k,f) hk)
 have hv:=block_bound (k*denominator) hs.2
 simp only[Nat.zero_add,Shape.fastCell] at hv
 rw[sumN_eq]
 exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hv) h₀
end
section
variable{μ:ℚ}
theorem icount(rows:Layers μ)(a:ℕ)(m L₀ W:ℕ)(cap:ℕ→ℚ)
  (hc:∀i,0≤cap i)
  (ha:∀i<rows.n,L₀+m*W≤ i→ rows.R i≤0)
  (hb:∀j< m, ∀i<rows.n,L₀+j*W≤ i→min (a:ℚ) (1024*rows.R i)≤cap j):
  (∑i∈range rows.n,min (a:ℚ) (1024*rows.R i))≤a*(L₀:ℚ)+(W:ℚ)*∑j∈range m,cap j:=by
 let f:=fun i=>if i<rows.n then min (a:ℚ) (1024*rows.R i) else 0
 have first: ∑i∈range rows.n,min (a:ℚ) (1024*rows.R i)≤ ∑i∈range (L₀+m*W),f i:=by
  rw[show(∑i∈range rows.n,min (a:ℚ) (1024*rows.R i))= ∑i∈range rows.n,f i from
   sum_congr rfl (fun i hi=>(if_pos (mem_range.mp hi)).symm)]
  rcases le_total rows.n (L₀+m*W) with h|h
  · apply sum_le_sum_of_subset_of_nonneg (range_mono h)
    intro i _ hi
    simp[f,mt mem_range.mpr hi]
  have hs:=sum_le_sum_of_subset_of_nonneg (f:=fun i=> -f i) (range_mono h) (by
   intro i hi hi'
   rw[neg_nonneg,show f i=min (a:ℚ) (1024*rows.R i) from if_pos (mem_range.mp hi)]
   exact(min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (ha _ (mem_range.mp hi) (le_of_not_gt (mt mem_range.mpr hi')))))
  simpa only[sum_neg_distrib,neg_le_neg_iff] using hs
 have aux (k:ℕ) (hk:k≤ m):
   ∑i∈range (L₀+k*W),f i≤a*(L₀:ℚ)+(W:ℚ)*∑j∈range k,cap j:=by
  induction k with
  | zero=>
   simp only[zero_mul,add_zero,sum_range_zero,mul_zero]
   calc
    _≤ ∑_∈range L₀,(a:ℚ):=by
     apply sum_le_sum
     intro i _
     unfold f
     split
     · exact min_le_left _ _
     exact Nat.cast_nonneg _
    _=_:=by simp[mul_comm]
  | succ k ih=>
   rw[Nat.succ_mul,←Nat.add_assoc,sum_range_add,sum_range_succ,mul_add,←add_assoc]
   refine add_le_add (ih (by omega)) ?_
   calc
    _≤ ∑_∈range W,cap k:=by
     apply sum_le_sum
     intro i _
     unfold f
     split
     · exact hb k hk _ ‹_› (Nat.le_add_right _ _)
     exact hc _
    _=_:=by simp
 exact first.trans (aux m le_rfl)
def clipped(a x:ℕ):=min (a*denominator) (6144*x)
def allowed(x:ℕ):ℚ:=6*(x:ℚ)/denominator
variable{M s w h:ℕ}{rows:Layers (value M)}{p:Shape}{fees:List (ℕ×ℕ)}
def available(fees:List (ℕ×ℕ))(k f:ℕ):=(k,f)∈fees
def Forces(rows:Layers (value M))(s h w:ℕ)(p:Shape):=
 ∀i<rows.n,0<rows.R i→ ∀j:ℕ,
  value (s+215100)*rows.scale+(j:ℚ)*(w*h:ℕ)<(i:ℚ)+1 →
  p.fits (j+1)=true∧rows.R i≤allowed (p.room (j+1))
theorem Licensed.excludes(ht:Licensed p w fees)(hh:0<h)
  (hs:rows.scale=(3*h*88024:ℕ))(hm:Ticketed rows (available fees) s)
  (hb:Forces rows s h w p):False:=by
 let z:=value (s+215100)
 have hz:0≤z:=rat_nonneg _ _
 obtain⟨m,hf,hc⟩:=ht
 let L₀:= ⌊z*rows.scale⌋₊
 have hl:(L₀:ℚ)≤z*rows.scale:=Nat.floor_le (mul_nonneg hz rows.pos.le)
 have hu:z*rows.scale<(L₀:ℚ)+1:=Nat.lt_floor_add_one _
 have step (j i:ℕ) (hi:i<rows.n) (hr:0<rows.R i) (hx:L₀+j*(w*h)≤ i):=
  hb i hi hr j (by
   have hy:(L₀:ℚ)+j*(w*h:ℕ)≤ i:=by exact_mod_cast hx
   linarith only[hy,hu])
 have hd:0<(denominator:ℚ):=by exact_mod_cast (show 0<denominator by decide)
 obtain⟨a,b,hab,ht⟩:=hm
 change ((a:ℚ)*z+1024*((b:ℚ)/100000000))*rows.scale≤_ at ht
 let cost:=fun j=>clipped a (p.room (j+1))
 have nn (j:ℕ):0≤(cost j:ℚ)/denominator:=by positivity
 have bound:=icount rows a m L₀ (w*h) _ nn (by
  intro i hi hx
  exact le_of_not_gt fun hr=>Bool.false_ne_true (hf.symm.trans (step m i hi hr hx).1)) (by
  intro j _ i hi hx
  rcases le_or_gt (rows.R i) 0 with hr|hr
  · exact(min_le_right _ _).trans ((mul_nonpos_of_nonneg_of_nonpos (by norm_num) hr).trans (nn j))
  have h:=(step j i hi hr hx).2
  unfold allowed at h
  apply(le_div_iff₀ hd).mpr
  unfold cost clipped
  rw[Nat.cast_min,Nat.cast_mul,Nat.cast_mul,min_mul_of_nonneg _ _ hd.le]
  apply min_le_min le_rfl
  push_cast
  linarith only[(le_div_iff₀ hd).mp h])
 have he:=ht.trans bound
 rw[add_mul,mul_assoc] at he
 have hh₁:=le_of_add_le_add_left (he.trans
  (add_le_add_left (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg a)) _))
 rw[←sum_div,hs] at hh₁
 let S:=sumN m cost
 have hS: ∑j∈range m,(cost j:ℚ)=(S:ℚ):=by unfold S;rw[sumN_eq,Nat.cast_sum]
 rw[hS,←mul_div_assoc _ (S:ℚ),le_div_iff₀ hd] at hh₁
 have good:100000000*(w:ℚ)*S<1024*(b:ℚ)*3*88024*denominator:=by
  exact_mod_cast (show 100000000*w*S<1024*b*3*88024*denominator from hc a b hab)
 push_cast at hh₁
 linarith only[hh₁,mul_lt_mul_of_pos_right good (show 0<(h:ℚ) by positivity)]
def EnhancedForces(rows:Layers (value M))(s h w:ℕ)(p:Shape):=
 ∀i<rows.n,0<rows.R i→ ∀j:ℕ,
  value (s+215100)*rows.scale+(j:ℚ)*(w*h:ℕ)<(i:ℚ)+1 →
  p.fastFits (j+1)=true∧rows.R i≤allowed (p.fastRoom (j+1))
theorem EnhancedLicensed.excludes(ht:EnhancedLicensed p w fees)(hh:0<h)
  (hs:rows.scale=(3*h*88024:ℕ))(hm:Ticketed rows (available fees) s)
  (hb:EnhancedForces rows s h w p):False:=by
 let z:=value (s+215100)
 have hz:0≤z:=rat_nonneg _ _
 obtain⟨m,hf,hc⟩:=ht
 let L₀:= ⌊z*rows.scale⌋₊
 have hl:(L₀:ℚ)≤z*rows.scale:=Nat.floor_le (mul_nonneg hz rows.pos.le)
 have hu:z*rows.scale<(L₀:ℚ)+1:=Nat.lt_floor_add_one _
 have step (j i:ℕ) (hi:i<rows.n) (hr:0<rows.R i) (hx:L₀+j*(w*h)≤ i):=
  hb i hi hr j (by
   have hy:(L₀:ℚ)+j*(w*h:ℕ)≤ i:=by exact_mod_cast hx
   linarith only[hy,hu])
 have hd:0<(denominator:ℚ):=by exact_mod_cast (show 0<denominator by decide)
 obtain⟨a,b,hab,ht⟩:=hm
 change ((a:ℚ)*z+1024*((b:ℚ)/100000000))*rows.scale≤_ at ht
 let cost:=fun j=>clipped a (p.fastRoom (j+1))
 have nn (j:ℕ):0≤(cost j:ℚ)/denominator:=by positivity
 have bound:=icount rows a m L₀ (w*h) _ nn (by
  intro i hi hx
  exact le_of_not_gt fun hr=>Bool.false_ne_true (hf.symm.trans (step m i hi hr hx).1)) (by
  intro j _ i hi hx
  rcases le_or_gt (rows.R i) 0 with hr|hr
  · exact(min_le_right _ _).trans ((mul_nonpos_of_nonneg_of_nonpos (by norm_num) hr).trans (nn j))
  have h:=(step j i hi hr hx).2
  unfold allowed at h
  apply(le_div_iff₀ hd).mpr
  unfold cost clipped
  rw[Nat.cast_min,Nat.cast_mul,Nat.cast_mul,min_mul_of_nonneg _ _ hd.le]
  apply min_le_min le_rfl
  push_cast
  linarith only[(le_div_iff₀ hd).mp h])
 have he:=ht.trans bound
 rw[add_mul,mul_assoc] at he
 have hh₁:=le_of_add_le_add_left (he.trans
  (add_le_add_left (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg a)) _))
 rw[←sum_div,hs] at hh₁
 let S:=sumN m cost
 have hS: ∑j∈range m,(cost j:ℚ)=(S:ℚ):=by unfold S;rw[sumN_eq,Nat.cast_sum]
 rw[hS,←mul_div_assoc _ (S:ℚ),le_div_iff₀ hd] at hh₁
 have good:100000000*(w:ℚ)*S<1024*(b:ℚ)*3*88024*denominator:=by
  exact_mod_cast (show 100000000*w*S<1024*b*3*88024*denominator from hc a b hab)
 push_cast at hh₁
 linarith only[hh₁,mul_lt_mul_of_pos_right good (show 0<(h:ℚ) by positivity)]
end
end
section
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
def fees0:List (ℕ×ℕ):=(Aster71.Swell.pairs18 35 358 4125714 955771 4 640836 162 108570456 0x49e916d550574a94011cae4f2a9e6834d68844893cc1e09b79d2609b15d50948ab59f57941c5fbe73a6ba095637f9e4b3100f2a131621f3e7cff417e6f9085c0e3b62960ba539931e275bc2890ed79edf3b9a48b6347c0af63b7bb6d24a69a946e98c3c0d93f6eaa0882b55f4d50518f92862c35f9)
def fees1:List (ℕ×ℕ):=(Aster71.Swell.pairs18 12 122 1918148 2704235 31 2014526 277 558023979 0x1932355326c8cd25daa0bd4e705b7c9ace1794f6ce8bcfd087a97c017333d3579bfdb836109c0862add41a07)
def fees2:List (ℕ×ℕ):=(Aster71.Swell.pairs18 10 164 2432840 2437314 45 1821683 247 449955948 0xac464a9dd34d8523afa3fd4ef5f5f6e2ad16107803126448fcabd213d8af9db41f5ae9bf)
def fees3:List (ℕ×ℕ):=(Aster71.Swell.pairs18 12 302 3707416 1287594 24 874737 180 166584240 0xc60456aa99fdab9d701941248e6b1b9ce87bf88d32da945219d97abedf5923eaa4b422c426f1e682f7)
def fees4:List (ℕ×ℕ):=[(425,4559917),(614,5459982),(770,5921720),(916,6149873),(1024,6199157)]
def shape0:Shape:=⟨154,0,0,0⟩
def parts0:List Block:=[⟨263,0xc3c09187ecb5f83c3000000000⟩,⟨308,0x3afaf941a3b3888d9280000000⟩]
theorem ready0:shape0.sound parts0=true :=Kq
theorem niE5:Licensed shape0 48 fees0:=license ready0 Kq
theorem niH2:Licensed shape0 52 fees1:=license ready0 Kq
theorem niJ9:Licensed shape0 53 fees2:=license ready0 Kq
theorem niM6:Licensed shape0 49 fees3:=license ready0 Kq
theorem niP3:Licensed shape0 34 fees4:=license ready0 Kq
def shape1:Shape:=⟨122,12,0,0⟩
def parts1:List Block:=[⟨313,0xd739ae5663de724dea84000000⟩,⟨171,0x2de6d549273387a11534000000⟩,⟨53,0x6968f1cf2f4adfe5a8c000000⟩,⟨12,0x20f6735255881ebae40000000⟩,⟨172,0x6a7429f6a6d1d8316f0000000⟩]
theorem ready1:shape1.sound parts1=true :=Kq
theorem niE6:Licensed shape1 48 fees0:=license ready1 Kq
theorem niH3:Licensed shape1 52 fees1:=license ready1 Kq
theorem niK0:Licensed shape1 53 fees2:=license ready1 Kq
theorem niM7:Licensed shape1 49 fees3:=license ready1 Kq
theorem niP4:Licensed shape1 34 fees4:=license ready1 Kq
def shape2:Shape:=⟨108,19,0,0⟩
def parts2:List Block:=[⟨341,0xdb790923ac58b98f1692000000⟩,⟨157,0x2584187382dcc74c0a02000000⟩,⟨317,0x1199134c341ca2d797fc000000⟩]
theorem ready2:shape2.sound parts2=true :=Kq
theorem niF7:Licensed shape2 48 fees0:=license ready2 Kq
theorem niI4:Licensed shape2 52 fees1:=license ready2 Kq
theorem niL1:Licensed shape2 53 fees2:=license ready2 Kq
theorem niN8:Licensed shape2 49 fees3:=license ready2 Kq
theorem niQ5:Licensed shape2 34 fees4:=license ready2 Kq
def shape3:Shape:=⟨99,22,0,0⟩
def parts3:List Block:=[⟨170,0x8a1f80646a6a3bfbec78000000⟩,⟨190,0x55f9a4ea97a5537d86c8000000⟩,⟨144,0x208aaa0686a4112e9b80000000⟩,⟨385,0x13c9af0faf5e729d634c000000⟩]
theorem ready3:shape3.sound parts3=true :=Kq
theorem niG5:Licensed shape3 48 fees0:=license ready3 Kq
theorem niJ2:Licensed shape3 52 fees1:=license ready3 Kq
theorem niL9:Licensed shape3 53 fees2:=license ready3 Kq
theorem niO6:Licensed shape3 49 fees3:=license ready3 Kq
theorem niR3:Licensed shape3 34 fees4:=license ready3 Kq
def shape4:Shape:=⟨94,24,0,0⟩
def parts4:List Block:=[⟨366,0xe002ba05b5c8c81bbf0e000000⟩,⟨570,0x327506ae5ff2d5ce053e000000⟩]
theorem ready4:shape4.sound parts4=true :=Kq
theorem niG6:Licensed shape4 48 fees0:=license ready4 Kq
theorem niJ3:Licensed shape4 52 fees1:=license ready4 Kq
theorem niM0:Licensed shape4 53 fees2:=license ready4 Kq
theorem niO7:Licensed shape4 49 fees3:=license ready4 Kq
theorem niR4:Licensed shape4 34 fees4:=license ready4 Kq
def shape5:Shape:=⟨90,25,0,0⟩
def parts5:List Block:=[⟨178,0x8e44316b2b6370cec21e000000⟩,⟨193,0x53115e27bb4b5627ab7c000000⟩,⟨607,0x31f1b90631d1644085fe000000⟩]
theorem ready5:shape5.sound parts5=true :=Kq
theorem niG7:Licensed shape5 48 fees0:=license ready5 Kq
theorem niJ4:Licensed shape5 52 fees1:=license ready5 Kq
theorem niM1:Licensed shape5 53 fees2:=license ready5 Kq
theorem niO8:Licensed shape5 49 fees3:=license ready5 Kq
theorem niR5:Licensed shape5 34 fees4:=license ready5 Kq
def shape6:Shape:=⟨85,26,0,0⟩
def parts6:List Block:=[⟨178,0x8e59a8cebd447bdf2758000000⟩,⟨194,0x53a147b824a599e21348000000⟩,⟨133,0x1cdcf5bd40dc329362e0000000⟩,⟨459,0x1605b0f6e2193bf3f120000000⟩,⟨71,0x609dbc129b7f0c7c8000000⟩]
theorem ready6:shape6.sound parts6=true :=Kq
theorem niG8:Licensed shape6 48 fees0:=license ready6 Kq
theorem niJ5:Licensed shape6 52 fees1:=license ready6 Kq
theorem niM2:Licensed shape6 53 fees2:=license ready6 Kq
theorem niO9:Licensed shape6 49 fees3:=license ready6 Kq
theorem niR6:Licensed shape6 34 fees4:=license ready6 Kq
def shape7:Shape:=⟨81,27,0,0⟩
def parts7:List Block:=[⟨191,0x95d9500e8e0ccc8aca48000000⟩,⟨222,0x56a09e6cc4c1779b28e1000000⟩,⟨556,0x27d0a87efb22cdd80805000000⟩,⟨101,0x6d67666242d9dddd3000000⟩]
theorem ready7:shape7.sound parts7=true :=Kq
theorem niG9:Licensed shape7 48 fees0:=license ready7 Kq
theorem niJ6:Licensed shape7 52 fees1:=license ready7 Kq
theorem niM3:Licensed shape7 53 fees2:=license ready7 Kq
theorem niP0:Licensed shape7 49 fees3:=license ready7 Kq
theorem niR7:Licensed shape7 34 fees4:=license ready7 Kq
def shape8:Shape:=⟨76,28,0,0⟩
def parts8:List Block:=[⟨178,0x8e4fda6c673b1b61df36000000⟩,⟨194,0x5384befb295006030ebe000000⟩,⟨132,0x1c9b87f7dc5412437824000000⟩,⟨454,0x15e1ff94368984ff779a000000⟩,⟨73,0x5c50200efbc1d88fe000000⟩]
theorem ready8:shape8.sound parts8=true :=Kq
theorem niH0:Licensed shape8 48 fees0:=license ready8 Kq
theorem niJ7:Licensed shape8 52 fees1:=license ready8 Kq
theorem niM4:Licensed shape8 53 fees2:=license ready8 Kq
theorem niP1:Licensed shape8 49 fees3:=license ready8 Kq
theorem niR8:Licensed shape8 34 fees4:=license ready8 Kq
def shape9:Shape:=⟨71,29,0,0⟩
def parts9:List Block:=[⟨178,0x8e5dcb67cb413d26e017000000⟩,⟨194,0x538a341bd78f9e86a1fe000000⟩,⟨565,0x31cdc3b319fc03d98f70000000⟩,⟨59,0x4d8744ff069ca4c0c000000⟩]
theorem ready9:shape9.sound parts9=true :=Kq
theorem niH1:Licensed shape9 48 fees0:=license ready9 Kq
theorem niJ8:Licensed shape9 52 fees1:=license ready9 Kq
theorem niM5:Licensed shape9 53 fees2:=license ready9 Kq
theorem niP2:Licensed shape9 49 fees3:=license ready9 Kq
theorem niR9:Licensed shape9 34 fees4:=license ready9 Kq
def naR7:Shape:=⟨62,30,0,0⟩
def nts8:List Block:=[⟨182,0x917ca6e6df3899aa7f88000000⟩,⟨195,0x5401ae0a8f781104b27c000000⟩,⟨131,0x1c75d7b59c939709be42000000⟩,⟨455,0x14ecf7ba632d944ba0e0000000⟩]
theorem na6k:naR7.sound nts8=true :=Kq
theorem niE7:Licensed naR7 48 fees0:=license na6k Kq
theorem niH4:Licensed naR7 52 fees1:=license na6k Kq
theorem niK1:Licensed naR7 53 fees2:=license na6k Kq
theorem niM8:Licensed naR7 49 fees3:=license na6k Kq
theorem niP5:Licensed naR7 34 fees4:=license na6k Kq
def naR8:Shape:=⟨53,32,0,0⟩
def nts9:List Block:=[⟨361,0xdfd33803daa33bb0d03f000000⟩,⟨541,0x32109ca4f419b6097890000000⟩]
theorem na6l:naR8.sound nts9=true :=Kq
theorem niE8:Licensed naR8 48 fees0:=license na6l Kq
theorem niH5:Licensed naR8 52 fees1:=license na6l Kq
theorem niK2:Licensed naR8 53 fees2:=license na6l Kq
theorem niM9:Licensed naR8 49 fees3:=license na6l Kq
theorem niP6:Licensed naR8 34 fees4:=license na6l Kq
def naR9:Shape:=⟨35,34,0,0⟩
def ntt0:List Block:=[⟨353,0xe06c17721c3089eddd78000000⟩,⟨496,0x3341622333644c14ec30000000⟩]
theorem na6m:naR9.sound ntt0=true :=Kq
theorem niE9:Licensed naR9 48 fees0:=license na6m Kq
theorem niH6:Licensed naR9 52 fees1:=license na6m Kq
theorem niK3:Licensed naR9 53 fees2:=license na6m Kq
theorem niN0:Licensed naR9 49 fees3:=license na6m Kq
theorem niP7:Licensed naR9 34 fees4:=license na6m Kq
def naS0:Shape:=⟨0,38,0,0⟩
def ntt1:List Block:=[⟨335,0xde4951f0630f2fdf4790000000⟩,⟨425,0x32a9a9893b9c21bb201c000000⟩]
theorem na6n:naS0.sound ntt1=true :=Kq
theorem niF0:Licensed naS0 48 fees0:=license na6n Kq
theorem niH7:Licensed naS0 52 fees1:=license na6n Kq
theorem niK4:Licensed naS0 53 fees2:=license na6n Kq
theorem niN1:Licensed naS0 49 fees3:=license na6n Kq
theorem niP8:Licensed naS0 34 fees4:=license na6n Kq
def naS1:Shape:=⟨6,1,0,0⟩
def ntt2:List Block:=[⟨192,0xc2bdae9ca6de175606e0000000⟩,⟨116,0x730cc1aec8ae5db4d6dc000000⟩,⟨76,0x4a534012c6ddc60c9404000000⟩,⟨86,0x531bc59402f8da4598b0000000⟩,⟨7,0x6b7e6139a9e1157aee8000000⟩,⟨56,0x357f27537f6b1924cb28000000⟩,⟨22,0x14e533bea0f105a62862000000⟩,⟨21,0x13e1c3f4e3124bbe93be000000⟩,⟨181,0xa8ce28f80046fc9926a0000000⟩,⟨11,0xa1caf36bdce4fad0c40000000⟩,⟨47,0x2b04a077b0340dbf7f78000000⟩,⟨7,0x6618176921795b44eb8000000⟩,⟨7,0x65fcbceed0c5149ac28000000⟩,⟨131,0x760d0b4f9a2faf221c88000000⟩,⟨2,0x1c8c006864528250146000000⟩,⟨67,0x3b74fd7fcc0ceea6249a000000⟩,⟨120,0x68fab4c8317cf53c7998000000⟩,⟨3,0x29989c52258eeab5b68000000⟩,⟨141,0x78d79b8b6207af667db8000000⟩,⟨51,0x2b101482d4ba3f19e128000000⟩,⟨25,0x14fc193df67aa3607922000000⟩,⟨16,0xd632a7eb04534218cf0000000⟩,⟨22,0x125a65c7a1ada50877a6000000⟩,⟨109,0x5a012802e529302194d0000000⟩,⟨20,0x10591240308a705bb058000000⟩,⟨43,0x22f95b10af636ff379e2000000⟩,⟨55,0x2c63a297a126bf7c2c24000000⟩,⟨31,0x18d9770bd109536dd04c000000⟩,⟨8,0x664973a7c566ff2e080000000⟩,⟨8,0x66282ed963f03435c90000000⟩,⟨40,0x1fcd6c6f07611321a540000000⟩,⟨7,0x58b6abec3871ad3ce3e000000⟩,⟨1,0xcaa6f53e9a1fe48932000000⟩,⟨32,0x19439c764b0d9b71ca60000000⟩,⟨32,0x19229f73e46b07f51360000000⟩,⟨32,0x1901bc7b2be7a1c8fc60000000⟩,⟨48,0x25452a03a93069361570000000⟩,⟨32,0x18aff6b7eecfe5e33ee0000000⟩,⟨15,0xb87458aca62ed16d33e000000⟩,⟨1,0xc48125ceaeb9ec8392000000⟩,⟨25,0x13262458f21b4b899874000000⟩,⟨49,0x254ee4bd062456f70fbc000000⟩,⟨49,0x25034493b0972359159e000000⟩,⟨49,0x24b8077176a29b7c28d8000000⟩,⟨8,0x5f7938afa56d0b00dc8000000⟩,⟨11,0x831278b5053468776e0000000⟩,⟨23,0x1114cf7d2ea265962be0000000⟩,⟨50,0x24e974a01c3a3b69bc52000000⟩,⟨8,0x5e0bb4f61d42abc7090000000⟩,⟨25,0x12518bf45a84fc2ba614000000⟩,⟨33,0x1810bd063ea05284430c000000⟩,⟨42,0x1e7093e6bf80f36481be000000⟩,⟨11,0x7effba991e367988f40000000⟩,⟨65,0x2e9be4a124b02f053a12000000⟩,⟨51,0x24381c5e8594fe62c10a000000⟩,⟨51,0x23e9935f4f80805f4de4000000⟩,⟨25,0x117e13ee009c5a0b6de0000000⟩,⟨9,0x647873fb2af377e3fb2000000⟩,⟨18,0xc87c5431c713f9bb0e0000000⟩,⟨34,0x1790b6d3def408c743e6000000⟩,⟨9,0x6371ec9daf916bb1fd8000000⟩,⟨69,0x2f56b74688aa14652352000000⟩,⟨52,0x234fe8da295e414e90d6000000⟩,⟨1,0xad0ee109fe9b261268000000⟩,⟨79,0x350b6992320e08aa09b8000000⟩,⟨8,0x554f4fea65142f33888000000⟩,⟨105,0x454ec2b181be46763ca0000000⟩,⟨2,0x14edcae0c0e1e2c6f06000000⟩,⟨135,0x5741de419422d83b08ec000000⟩,⟨36,0x16ecf8e48777375e94e6000000⟩,⟨19,0xc0ab3a3f4a097a4d608000000⟩,⟨146,0x5b353692d99a4711ea76000000⟩,⟨46,0x1c413bfb94c7782a5c6a000000⟩,⟨84,0x33017039f40b09ec566c000000⟩,⟨28,0x10d554f943374e89298c000000⟩,⟨80,0x2fa24c1cfbf1c4d22ae8000000⟩,⟨129,0x4b61e60e0b8da74cce12000000⟩,⟨63,0x242e2c7a41fdd60040ce000000⟩,⟨92,0x3418381b05affeae3af0000000⟩,⟨100,0x37a30ce69a837e5e37f0000000⟩,⟨192,0x67fa77870df7ba45d6e0000000⟩,⟨66,0x22e3c60b9efac18dde06000000⟩,⟨126,0x4169b2d7daa9112b5cda000000⟩,⟨59,0x1e1881514735c000c512000000⟩,⟨133,0x429b96907ecda425d9ce000000⟩,⟨192,0x5d2e234cd5e20c4e02e0000000⟩,⟨192,0x59bb69ef8c0b68ef66e0000000⟩,⟨16,0x7530998e40e494d3d88000000⟩,⟨176,0x4f08b0fbe73cce7d8d58000000⟩,⟨115,0x3223dbfa1ea1ce90b4d2000000⟩,⟨45,0x134d177289a18ef787be000000⟩,⟨32,0xd9df09ace295917f250000000⟩,⟨192,0x4fd4b512703be32f92e0000000⟩,⟨192,0x4cacfc809b843b38f6e0000000⟩,⟨192,0x4997891cdb115c7c5ae0000000⟩,⟨192,0x469429b211aee4b9bee0000000⟩,⟨3,0x1144b286c1142982fc2000000⟩,⟨189,0x428e61e2b6172f18f31e000000⟩,⟨192,0x40c2e1f2ef49a12286e0000000⟩,⟨192,0x3df497345bde10cdeae0000000⟩,⟨165,0x330d812d4c4bd285e040000000⟩,⟨27,0x82a1a6cfe658bed6ea0000000⟩,⟨192,0x388bbdef9e8f27d2b2e0000000⟩,⟨192,0x35f0ccff3a430aac16e0000000⟩,⟨192,0x336697940098a4bf7ae0000000⟩,⟨192,0x30ecec78d45b93ccdee0000000⟩,⟨192,0x2e839a789857759442e0000000⟩,⟨192,0x2c2a705e2f57e7d5a6e0000000⟩,⟨192,0x29e13cf47c2888510ae0000000⟩,⟨192,0x27a7cf066194f4c66ee0000000⟩,⟨192,0x257df55ec268caf5d2e0000000⟩,⟨192,0x23637ec8816fa89f36e0000000⟩,⟨192,0x21583a0e81752b829ae0000000⟩,⟨69,0xb7ec7f9e3755b2fb980000000⟩,⟨123,0x13dd2e01c1cf96304560000000⟩,⟨192,0x1d6e815acfaa97f762e0000000⟩,⟨192,0x1b8faaf6e371bd08c6e0000000⟩,⟨192,0x19bf419ac365fe542ae0000000⟩,⟨147,0x128569174b6446607d32000000⟩,⟨45,0x577aafa06eeb33911ae000000⟩,⟨192,0x1648f12573044c98f2e0000000⟩,⟨192,0x14a2a7a20845951256e0000000⟩,⟨192,0x130a0651f4e270c5bae0000000⟩,⟨192,0x117edc001ba67d731ee0000000⟩,⟨192,0x1000f7775f5d58da82e0000000⟩,⟨192,0xe902782a2d2a0bbe6e0000000⟩,⟨192,0xd2c3aecc8d1f2d74ae0000000⟩,⟨192,0xbd50080b426ececaee0000000⟩,⟨192,0xa8a4709479d2cbc12e0000000⟩,⟨192,0x94bdd516600500576e0000000⟩,⟨192,0xb3859c2e3b131896860000000⟩,⟨192,0xd3c77c06d49fb208d00000000⟩,⟨192,0xa95616ca4561c0f5d00000000⟩,⟨192,0x84fba415ac719262d00000000⟩,⟨192,0x663f5bb8a080e64fd00000000⟩,⟨192,0x4ca87582b8417cbcd00000000⟩,⟨192,0x37be29438a6515a9d00000000⟩,⟨192,0x2707aecaad9d7116d00000000⟩,⟨192,0x1a0c3de7b89c4f03d00000000⟩,⟨192,0x10530e6a42136f70d00000000⟩,⟨192,0x9635821e0b4925dd00000000⟩,⟨192,0x4c452de2b3177cad00000000⟩,⟨192,0x1fd366eb83bdfb7d00000000⟩,⟨192,0x953aa31e858a24d00000000⟩,⟨192,0x13974af4c03711d00000000⟩,⟨78,0x2363c3047d5f0f2000000⟩]
theorem na6o:naS1.sound ntt2=true :=Kq
theorem niF1:Licensed naS1 3 fees0:=license na6o Kq
theorem niH8:Licensed naS1 3 fees1:=license na6o Kq
theorem niK5:Licensed naS1 3 fees2:=license na6o Kq
theorem niN2:Licensed naS1 3 fees3:=license na6o Kq
theorem niP9:Licensed naS1 3 fees4:=license na6o Kq
def naS2:Shape:=⟨4,1,0,8⟩
def ntt3:List Block:=[⟨192,0xc2b63932b620fa876142000000⟩,⟨113,0x700f59ca377c254af75f000000⟩,⟨79,0x4d3df987fcd0ccd20923000000⟩,⟨82,0x4f3a1513e3f734bd2ed9000000⟩,⟨7,0x6b8045b6eee0dd14455c00000⟩,⟨57,0x3673744764ce80a6111c400000⟩,⟨21,0x13f1e8e62d676f0bed75400000⟩,⟨25,0x17a9ae84a8313b7e3e01c00000⟩,⟨177,0xa5081d34d10914fd8039000000⟩,⟨15,0xdc92c2c94cdee12eec9000000⟩,⟨43,0x27591078413c228b04e8c00000⟩,⟨8,0x74ae37ef05d97983361c00000⟩,⟨7,0x65fade335320d55cd5e400000⟩,⟨133,0x77d56652d0b0c64bc551400000⟩,⟨1,0xe453571a8811f17348000000⟩,⟨67,0x3b73e170e7ead82064dd000000⟩,⟨120,0x68fbdf9b0bcba79671e0400000⟩,⟨5,0x45536a2e197099d46c4c00000⟩,⟨141,0x78d61ed5f7f566cb908b800000⟩,⟨51,0x2b119be16a94f6c27c36800000⟩,⟨27,0x16aa431928e3c21a887c400000⟩,⟨16,0xd63089355f1bf18b760800000⟩,⟨23,0x132f9b1e943eae0d5f55c00000⟩,⟨110,0x5ad324faa6d87d3ca90c000000⟩,⟨16,0xd153660a207658ac3c3800000⟩,⟨48,0x270e076531948b7f5242800000⟩,⟨56,0x2d32bf73b816be4e3a0fc00000⟩,⟨33,0x1a7384c0c195dca35a0a000000⟩,⟨8,0x6645a671707838dda9fc00000⟩,⟨8,0x66251585d4a420be714c00000⟩,⟨39,0x1f0234dcf391085b7331400000⟩,⟨1,0xcaeac71d6a6278b5e9800000⟩,⟨8,0x65625100ba067f4f23ac00000⟩,⟨33,0x1a0dfc1d7946efd2f4ec000000⟩,⟨33,0x19ebb7ee87283fb060f1800000⟩,⟨32,0x19020405e51d97ef57bd000000⟩,⟨50,0x26d325a7e145a19de6d8400000⟩,⟨33,0x19754368e40b816320a3000000⟩,⟨2,0x189e6d8f52af56add48000000⟩,⟨15,0xb8653cbbc02b288dde7800000⟩,⟨25,0x1325c27e6858e98eafdcc00000⟩,⟨50,0x2611da5c85973fa4c031800000⟩,⟨51,0x2685ef39bc4b7d54d8d5c00000⟩,⟨50,0x2577b6ac7153878951ee800000⟩,⟨1,0xbf0e0dd68b50c3f108000000⟩,⟨8,0x5f766d9bd75e066f215400000⟩,⟨34,0x1945e68b5b448e7f4e33000000⟩,⟨51,0x25a7a764fe3fc99cb638c00000⟩,⟨9,0x69d03fae8d97f3b5023400000⟩,⟨26,0x130d5c5eaedc77cd44c7c00000⟩,⟨35,0x1985e26aa99c1055f914000000⟩,⟨29,0x150a3b4f89ae9f5f2482000000⟩,⟨14,0xa1f58637087ad057e8f800000⟩,⟨79,0x38b2684951c5a204c271800000⟩,⟨52,0x24ee0b0193d380fdd4cb000000⟩,⟨47,0x211d57f01da6918ee276000000⟩,⟨7,0x4e91e083ca7297c0ef5400000⟩,⟨36,0x192acf8e62d8a259e5cf800000⟩,⟨18,0xc876aa13ba37d451b09400000⟩,⟨36,0x18f2f485b763136cb126800000⟩,⟨8,0x58649b750a8f2808746c00000⟩,⟨73,0x32152d9c38d6acd5eafcc00000⟩,⟨14,0x989947f45f7c227244a000000⟩,⟨41,0x1bce861601b567d5e84d400000⟩,⟨82,0x370f795b977d26b55382000000⟩,⟨10,0x6aa1dc55427df10f718000000⟩,⟨59,0x271996e2ad1ee49393dac00000⟩,⟨52,0x22264f6fcc9920925267800000⟩,⟨140,0x5a8189e22ddcb327f39a800000⟩,⟨2,0x1472437f3c5cf3cfd54800000⟩,⟨38,0x183338e28a10696d0a3fc00000⟩,⟨152,0x5f4b0ee8d0b9179ecdadc00000⟩,⟨23,0xe360e157bc95d1bd436c00000⟩,⟨138,0x5421c86af20a1a502d2fc00000⟩,⟨30,0x1208bd99abd51a3f43b3800000⟩,⟨1,0x997c8f39199bd42f68000000⟩,⟨192,0x71456c71b26b290223c2000000⟩,⟨29,0x10cac2820d43ed9af92b000000⟩,⟨163,0x5cdc62b9fb036ad9e9d7000000⟩,⟨3,0x1af628e3a04abcd6d57000000⟩,⟨189,0x686f7f0ba46f7dae44eb000000⟩,⟨192,0x66ac48ceae6f61ba9182000000⟩,⟨7,0x3ade291f09db534d9ed400000⟩,⟨185,0x5fa1203df07969a0a6d4c00000⟩,⟨15,0x79e851de091bb55acf7800000⟩,⟨177,0x58683326ee181b1ad30a800000⟩,⟨192,0x5cd31286bec6562f8f42000000⟩,⟨192,0x59b3bba0e86bc3b6ae82000000⟩,⟨26,0xbe9517504fd8fe330fbc00000⟩,⟨166,0x4abf0cdb6cfc0cc6acc6400000⟩,⟨159,0x4583842e926284824417000000⟩,⟨33,0xe2d21d5decd322ad8eb000000⟩,⟨17,0x7450474e3c0c5f64fa8000000⟩,⟨175,0x49873a69076d796e1c9a000000⟩,⟨192,0x4dfad5afd475bc73cb82000000⟩,⟨192,0x4b3c17ff10e70b7f3ac2000000⟩,⟨192,0x488fb40273c3622aba02000000⟩,⟨165,0x3c467211dea90b29fdfe400000⟩,⟨27,0x9aee690e10342f04b43c00000⟩,⟨192,0x436cb57aa6a3b4f1e882000000⟩,⟨192,0x40f57ad6ca0bd45597c2000000⟩,⟨192,0x3e8f59b5baa741e95702000000⟩,⟨192,0x3c3a03c7f898eb512642000000⟩,⟨71,0x15b17a905340048fb133400000⟩,⟨121,0x2443b0dfa02411a1544ec00000⟩,⟨192,0x37c083c209ec602cf4c2000000⟩,⟨192,0x359bc0848a75bee8f402000000⟩,⟨192,0x3386962fb2a480090342000000⟩,⟨192,0x3180b9edaf7d49312282000000⟩,⟨192,0x2f89e19a9d65180551c2000000⟩,⟨192,0x2da1c3c4882142299102000000⟩,⟨192,0x2bc817ab6ad77541e042000000⟩,⟨192,0x29fc9541300db6f23f82000000⟩,⟨192,0x283ef529b1aa64deaec2000000⟩,⟨192,0x268ef0bab8f434ab2e02000000⟩,⟨192,0x24ec41fbfe9233fbbd42000000⟩,⟨192,0x2356a3a72a8bc8745c82000000⟩,⟨192,0x21cdd127d448afb90bc2000000⟩,⟨187,0x1f7eca8b7d69c7e924a5400000⟩,⟨5,0xd2bc1005273784a65cc00000⟩,⟨192,0x1ee180d1ab8d25369a42000000⟩,⟨192,0x1d7d7d4bb4c5e6b77982000000⟩,⟨192,0x1c253a3cf324619468c2000000⟩,⟨192,0x1ad8768aaaf20b716802000000⟩,⟨192,0x1996f1cc0fd8b1f27742000000⟩,⟨192,0x18606c4a44e27abb9682000000⟩,⟨42,0x52cc3ae04924030afec400000⟩,⟨150,0x1207e35257e7a34015d5c00000⟩,⟨192,0x1613639b5869c1b60502000000⟩,⟨192,0x14fc647a29dd432f5442000000⟩,⟨192,0x13ef6cadb15fed80b382000000⟩,⟨192,0x12ec3ff8bedd9e4e22c2000000⟩,⟨192,0x11f2a2d011a28b3ba202000000⟩,⟨192,0x11025a5a585b41ed3142000000⟩,⟨192,0x101b2c703114a806d082000000⟩,⟨192,0xf3cdf9c293bfb2c7fc2000000⟩,⟨192,0xe673b1abd9ed1023f02000000⟩,⟨192,0xd9a06da5a6b172c0e42000000⟩,⟨192,0xcd50b7b5b2f134ded82000000⟩,⟨192,0xc1812500ad9630bdcc2000000⟩,⟨192,0xb62e55ca3b8fc09dc02000000⟩,⟨192,0xab54f574f7d2bebeb42000000⟩,⟨192,0xa0f1ba8273598560a82000000⟩,⟨192,0x970166933523eec39c2000000⟩,⟨192,0x8d80c666ba375527902000000⟩,⟨192,0x846cb1db759e92cc842000000⟩,⟨192,0x7bc20beed06a01f2782000000⟩,⟨192,0x737dc2bd29af7cd96c2000000⟩,⟨192,0x6b9ccf81d68a5dc1602000000⟩,⟨192,0x641c3697221b7eea542000000⟩,⟨192,0x5cf907764d893a94482000000⟩,⟨192,0x56305cb78fff6aff3c2000000⟩,⟨192,0x4fbf5c1216af6a6b302000000⟩,⟨192,0x49a3365c04d01318242000000⟩,⟨192,0x43d9278a739dbf46182000000⟩,⟨192,0x3e5e76b1725a49350c2000000⟩,⟨192,0x39307604064d0b25002000000⟩,⟨192,0x344c82d42ac2df55f42000000⟩,⟨192,0x2fb00592d10e2007e82000000⟩,⟨192,0x2b5871cfe086a77adc2000000⟩,⟨192,0x2743463a3689cfeed02000000⟩,⟨192,0x236e0c9fa67a73a3c42000000⟩,⟨192,0x1fd659ecf9c0ecd9b82000000⟩,⟨192,0x1c79ce2defcb15d0ac2000000⟩,⟨192,0x1956148d3e0c48c8a02000000⟩,⟨192,0x1668e3548ffd6001942000000⟩,⟨192,0x13affbec871cb5bb882000000⟩,⟨192,0x11292adcbaee24367c2000000⟩,⟨192,0xed247cbb8fb05b2702000000⟩,⟨192,0xca9357f04d2346f642000000⟩,⟨192,0xaabe1db18080aad582000000⟩,⟨192,0xbac792e9e4d6a4339a000000⟩,⟨192,0xda37b8db852c26c0c0000000⟩,⟨192,0xa2603ac531272d20c0000000⟩,⟨192,0x754fa45d6aee5380c0000000⟩,⟨192,0x51bb6055f6a199e0c0000000⟩,⟨192,0x36658f0c0c610040c0000000⟩,⟨192,0x221d0688584c86a0c0000000⟩,⟨192,0x13bd527efa842d00c0000000⟩,⟨192,0xa2eb44f8727f360c0000000⟩,⟨192,0x46623050657d9c0c0000000⟩,⟨192,0x1654b55f433e020c0000000⟩,⟨192,0x3a8fa440dc0680c0000000⟩,⟨117,0x13a2426cce54762000000⟩]
theorem na6p:naS2.sound ntt3=true :=Kq
theorem niF2:Licensed naS2 3 fees0:=license na6p Kq
theorem niH9:Licensed naS2 3 fees1:=license na6p Kq
theorem niK6:Licensed naS2 3 fees2:=license na6p Kq
theorem niN3:Licensed naS2 3 fees3:=license na6p Kq
theorem niQ0:Licensed naS2 3 fees4:=license na6p Kq
def naH5:Shape:=⟨2,2,0,0⟩
def ntt4:List Block:=[⟨219,0xdd7d0c5cd8f17489b356000000⟩,⟨312,0x12ee08657a0de5f638e14000000⟩,⟨468,0x1ab39e6dfef8bc0ea2a7a000000⟩,⟨351,0x12bd047c42b6b28a5c1d0000000⟩,⟨131,0x6b80c4b94f3ba2ed311c000000⟩,⟨74,0x3bb09f8f1fed1133809a000000⟩,⟨67,0x356748d7c22c27f23da2000000⟩,⟨75,0x3b1037fde32b260188c0000000⟩,⟨68,0x34e6a11efb2463326906000000⟩,⟨30,0x1724abe8a087c120bde0000000⟩,⟨38,0x1d24d155c80a7c9070ce000000⟩,⟨38,0x1cf41280ddc4e2f489d0000000⟩,⟨39,0x1d84a1b0b9710692726c000000⟩,⟨38,0x1c91db851b01b0790e06000000⟩,⟨39,0x1d20373a8d5d2c25c090000000⟩,⟨38,0x1c3063bf1c61833fdf8e000000⟩,⟨39,0x1cbc90c6480f60e93328000000⟩,⟨55,0x283167b83dcb8123f36c000000⟩,⟨55,0x27ce2747a00d9f4a0d24000000⟩,⟨63,0x2d1f1b544f1cf7c9d406000000⟩,⟨80,0x3892b904a199e4591408000000⟩,⟨80,0x37c4e6141af213cd1a88000000⟩,⟨65,0x2cb9952035c28a72b69a000000⟩,⟨41,0x1bf1223a437f1e90bfec000000⟩,⟨16,0xad91104e63ab50b79d8000000⟩,⟨16,0xad1009b2f56d8d91658000000⟩,⟨8,0x5657b36e72cfd0694dc000000⟩,⟨25,0x10d02cca13e847131db4000000⟩,⟨25,0x10bc9636a977e20cb618000000⟩,⟨8,0x556f0646a844f804974000000⟩,⟨25,0x10a2ceddb2128e22a4c2000000⟩,⟨8,0x54eb43872531c6d280c000000⟩,⟨8,0x54cb63cf3b83438d7ac000000⟩,⟨8,0x54ab8ae3fb314c8e14c000000⟩,⟨17,0xb382e7efa2d2f658ac8000000⟩,⟨41,0x1aea2ca5d61fefb63e30000000⟩,⟨126,0x5172ae781a1f9ab72d5c000000⟩,⟨162,0x65f1decf8531b73651f4000000⟩,⟨191,0x7440c224f0e5be561f2c000000⟩,⟨230,0x867298f2574ed4dacb1e000000⟩,⟨274,0x98761395a2647b1e2636000000⟩,⟨330,0xacd68796b920dadd1dcc000000⟩,⟨445,0xd7251387395fd30a0790000000⟩,⟨352,0x9c3bf49e373aae494450000000⟩,⟨368,0x96c5f7577578c9652788000000⟩,⟨493,0xb6dda423f4a173de5c5e000000⟩,⟨167,0x39329913d1d6a72cfaac000000⟩,⟨184,0x3c57bc4eeee9694bd0e4000000⟩,⟨163,0x332a773aae68ca268464000000⟩,⟨129,0x27007ea498ceffbd7836000000⟩,⟨117,0x22419fb4b727eeec5e7a000000⟩,⟨664,0xaf26a25c547411c7d4b4000000⟩,⟨1500,0x120849471ad7b0408197e000000⟩,⟨1500,0xa8c8103a9d756ff4e406000000⟩,⟨1500,0x52aec3072ec66c2935ce000000⟩,⟨1500,0x1c2fe6ec905bcaa9b8d6000000⟩,⟨1343,0x3416b139d57adc6f2e0000000⟩]
theorem na6q:naH5.sound ntt4=true :=Kq
theorem niF3:Licensed naH5 3 fees0:=license na6q Kq
theorem niI0:Licensed naH5 3 fees1:=license na6q Kq
theorem niK7:Licensed naH5 3 fees2:=license na6q Kq
theorem niN4:Licensed naH5 3 fees3:=license na6q Kq
theorem niQ1:Licensed naH5 3 fees4:=license na6q Kq
def naV7:Shape:=⟨9,0,0,0⟩
def ntt5:List Block:=[⟨1500,0x5790e08976031b7b20bea000000⟩,⟨1500,0x45dffa549f6b627d5deda000000⟩,⟨1500,0x342f141fc8d3a97f9b1ca000000⟩,⟨1500,0x227e2deaf23bf081d84ba000000⟩,⟨1500,0x179344bf4416c1017dda9000000⟩,⟨1500,0x5151c75ca84898baf6b2000000⟩,⟨780,0x121095cb66fa1baedda000000⟩]
theorem na3t:naV7.sound ntt5=true :=Kq
theorem niF4:Licensed naV7 3 fees0:=license na3t Kq
theorem niI1:Licensed naV7 3 fees1:=license na3t Kq
theorem niK8:Licensed naV7 3 fees2:=license na3t Kq
theorem niN5:Licensed naV7 3 fees3:=license na3t Kq
theorem niQ2:Licensed naV7 3 fees4:=license na3t Kq
def naV8:Shape:=⟨0,0,0,31⟩
def ntt6:List Block:=[⟨192,0xc35420b73a9819d7400c000000⟩,⟨192,0xbf1525a4cec9cd1cd20c000000⟩,⟨7,0x6e2e68649fecf6c990b800000⟩,⟨185,0xb3f3440c18fcb0f5cb00800000⟩,⟨15,0xe6af45091215ddc75df000000⟩,⟨9,0x8a3635a6fa990cabae6800000⟩,⟨70,0x42de27dfcba9b5ce9ca0a00000⟩,⟨26,0x18b15f9156a9c8d10545600000⟩,⟨72,0x43f95063d40ec6612360800000⟩,⟨172,0x9ff71103b71aeb73ee73c00000⟩,⟨20,0x12612369d443fb799998400000⟩,⟨50,0x2dbf3eb2af3d97cb89e7600000⟩,⟨9,0x834320b7d42665168c5e00000⟩,⟨8,0x748d5dac31655f976df800000⟩,⟨125,0x70dcf2c22ffa461cb07f400000⟩,⟨32,0x1c9a867b9e55d23d80c2000000⟩,⟨79,0x461c33b490ac12f79ecf000000⟩,⟨81,0x4723841884c068438c7b000000⟩,⟨58,0x32797c5a8512869010dde00000⟩,⟨134,0x7321c6dbc2e17a2e2d2e200000⟩,⟨32,0x1b3032cacfbbb8aa06c2000000⟩,⟨87,0x49526765e13da35809f2800000⟩,⟨18,0xf0faad712f44fad71c9200000⟩,⟨26,0x15b06e5f9234aa49bfd1200000⟩,⟨29,0x181994bc86035e0a8dbd400000⟩,⟨93,0x4ca1eebee750c12c736a600000⟩,⟨70,0x3905f78220a11ba9342c600000⟩,⟨29,0x177566d068658a73ba75400000⟩,⟨32,0x19c5df1a01219f168cc2000000⟩,⟨35,0x1c0dd96d7506171fea32c00000⟩,⟨8,0x6647e7200e28ddb30a7800000⟩,⟨9,0x72ecccadf3599fdd3b2000000⟩,⟨44,0x22fb4ecb46f99180fab9c00000⟩,⟨8,0x6561ac9d0ae19d72aa4800000⟩,⟨35,0x1ba284f83fd2c68c6539c00000⟩,⟨21,0x10835fad56ceca9aee25c00000⟩,⟨14,0xafb0668636b5484be05200000⟩,⟨35,0x1b5a473334a177b2f31c000000⟩,⟨52,0x2860afd00a641eda14bac00000⟩,⟨35,0x1b007e16146f27fc7790a00000⟩,⟨18,0xdd4ee645d7d33b5f6af600000⟩,⟨26,0x13e9cff2c4fa65727fc8600000⟩,⟨12,0x92a1d13bf63219dd227c00000⟩,⟨40,0x1e6db681dc78ba8e9686800000⟩,⟨53,0x2808b36646303f1ef50be00000⟩,⟨52,0x26f6d4e5cc0ee34f2138c00000⟩,⟨9,0x6b651b6b4829c3ca9c0c00000⟩,⟨34,0x1945dfa5e714d1a33990e00000⟩,⟨4,0x2f6ebafa29d363d87ef400000⟩,⟨49,0x242a7d74dbb0d50dde51200000⟩,⟨9,0x69cd7d445fbc6704b2cc00000⟩,⟨26,0x130d04f307147ddca170600000⟩,⟨35,0x1985bde4c7779ce0338e400000⟩,⟨43,0x1f29b8547193ff4482fde00000⟩,⟨30,0x159d90525f517ee02891a00000⟩,⟨49,0x231515617d82d978f4e9200000⟩,⟨52,0x24ed83d112cc80829b5ac00000⟩,⟨52,0x249dc8bbd555ece1d22cc00000⟩,⟨35,0x1878628d66e0adbcc0ec200000⟩,⟨4,0x2c9a13988c9f30b18af400000⟩,⟨14,0x9bdfd2daea47e23b345200000⟩,⟨35,0x1841b02070b05fc0583c000000⟩,⟨8,0x586491e922e0c2bbed5800000⟩,⟨70,0x30068073972c6e102211600000⟩,⟨52,0x234f87318ebd6e499a75c00000⟩,⟨13,0x8c76c911214d481472e400000⟩,⟨66,0x2c4520eb5f1e87c8282c600000⟩,⟨9,0x5ff799aeb4038748d9fe00000⟩,⟨104,0x44a201790b3706a457d9800000⟩,⟨13,0x87dd391281d874f5266400000⟩,⟨118,0x4c2fc1948267943c2da5a00000⟩,⟨35,0x164a1021d984833385d3000000⟩,⟨39,0x18aba2c7b5f8ea063e93600000⟩,⟨118,0x4993b746857b751444b5a00000⟩,⟨74,0x2d52c225209b3fa73f56600000⟩,⟨48,0x1d0fc72008ad7131bfd3000000⟩,⟨26,0xfa1838eb7dbf78fb18fe00000⟩,⟨118,0x45f633aa79beff3fa4a9200000⟩,⟨74,0x2b0e59ea51a73b2eec52e00000⟩,⟨118,0x435a295c7cd2e017bbb9200000⟩,⟨22,0xc613b427369e3247817a00000⟩,⟨170,0x5dc84cf1ef41eb67c1f4600000⟩,⟨143,0x4c4f5489d79a19b5b58f000000⟩,⟨49,0x199b38981f43681c167d000000⟩,⟨108,0x3776420d827c704e156fc00000⟩,⟨84,0x2a3550020892c4c9489c400000⟩,⟨192,0x5d6c96fd1f40e85cf00c000000⟩,⟨160,0x4a9c28b315ea470625ca000000⟩,⟨32,0xe9173379d88549c5c42000000⟩,⟨192,0x54eea0d847a44ee8140c000000⟩,⟨3,0x14b1a9563b3962fc5a0c00000⟩,⟨35,0xf03451214563695abd3e00000⟩,⟨154,0x4061461e63cc35683497600000⟩,⟨192,0x4c70aab37007b573380c000000⟩,⟨192,0x4831afa1043968b8ca0c000000⟩,⟨46,0x10aa7f0bb04f309cddef200000⟩,⟨146,0x33483582e81beb617e1ce00000⟩,⟨192,0x3fb3b97c2c9ccf43ee0c000000⟩,⟨151,0x2f1dc165add8c0803212800000⟩,⟨41,0xc56fd0412f5c2094df9800000⟩,⟨192,0x3735c357550035cf120c000000⟩,⟨192,0x32f6c844e931e914a40c000000⟩,⟨192,0x2eb7cd327d639c5a360c000000⟩,⟨192,0x2a78d22011954f9fc80c000000⟩,⟨192,0x2639d70da5c702e55a0c000000⟩,⟨192,0x21fadbfb39f8b62aec0c000000⟩,⟨10,0x1a748d41809b44d67cee00000⟩,⟨182,0x1c149814b620b523163d200000⟩,⟨185,0x18a21a6e2fd3ba686f86a00000⟩,⟨7,0xdacb683288624da085600000⟩,⟨192,0x153deac3f68dcffba20c000000⟩,⟨192,0x10feefb18abf8341340c000000⟩,⟨192,0xcbff49f1ef13686c60c000000⟩,⟨192,0x880f98cb322e9cc580c000000⟩,⟨192,0x441fe7a47549d11ea0c000000⟩,⟨97,0x8961549134d33de6e2200000⟩]
theorem ready18:naV8.sound ntt6=true :=Kq
theorem niF5:Licensed naV8 3 fees0:=license ready18 Kq
theorem niI2:Licensed naV8 3 fees1:=license ready18 Kq
theorem niK9:Licensed naV8 3 fees2:=license ready18 Kq
theorem niN6:Licensed naV8 3 fees3:=license ready18 Kq
theorem niQ3:Licensed naV8 3 fees4:=license ready18 Kq
def naV9:Shape:=⟨0,0,35001,0⟩
def ntt7:List Block:=[⟨3,0x3042116483caad59843e00000⟩,⟨2,0x1f3fc22679ea1670b01d00000⟩,⟨1,0xf58fe3de0c5ef483f3e00000⟩,⟨3,0x2cef6f6431955e185a7800000⟩,⟨1,0xe9bf6af959da4c7fd1200000⟩,⟨1,0xe6cb4cc02d39227ec8700000⟩,⟨1,0xe3d72e870097f87dbfc00000⟩,⟨2,0x1bed202627b4c72f865700000⟩,⟨1,0xdafad3db7ab47a7aa5b00000⟩,⟨1,0xd806b5a24e1350799d000000⟩,⟨2,0x1a7311099164322f01ff00000⟩,⟨1,0xcf2a5af6c82fd27682f00000⟩,⟨1,0xcc363cbd9b8ea8757a400000⟩,⟨1,0xc9421e846eed7e7471900000⟩,⟨1,0xc64e004b424c547368e00000⟩,⟨1,0xc359e21215ab2a7260300000⟩,⟨1,0xc065c3d8e90a007157800000⟩,⟨1,0xbd71a59fbc68d6704ed00000⟩,⟨1,0xba7d87668fc7ac6f46200000⟩,⟨1,0xb789692d6326826e3d700000⟩,⟨1,0xb4954af43685586d34c00000⟩,⟨1,0xb1a12cbb09e42e6c2c100000⟩,⟨1,0xaead0e81dd43046b23600000⟩,⟨1,0xabb8f048b0a1da6a1ab00000⟩,⟨1,0xa8c4d20f8400b06912000000⟩,⟨1,0xa5d0b3d6575f866809500000⟩,⟨1,0xa2dc959d2abe5c6700a00000⟩,⟨1,0x9fe87763fe1d3265f7f00000⟩,⟨1,0x9cf4592ad17c0864ef400000⟩,⟨1,0x9a003af1a4dade63e6900000⟩,⟨2,0x12b241b37c3d23ec4b3100000⟩,⟨1,0x9123e0461ef76060cc800000⟩,⟨3,0x1a1b2eb7b511f251c31600000⟩,⟨2,0x107b2b089ac4446b84ad00000⟩,⟨4,0x1ebf3f66540fa95642d600000⟩,⟨2,0xe44145db94b64eabe2900000⟩,⟨1,0x6db275980769685464400000⟩,⟨5,0x1f82e869e879d939672f00000⟩,⟨5,0x1ae5793092be0797c99c00000⟩,⟨12,0x2db8e22e7d44a6727fae00000⟩,⟨4,0x9556447d07f38cec3da00000⟩,⟨11,0xa7017eeaf3edba345cc00000⟩]
theorem na3u:naV9.sound ntt7=true :=Kq
theorem niF6:Licensed naV9 3 fees0:=license na3u Kq
theorem niI3:Licensed naV9 3 fees1:=license na3u Kq
theorem niL0:Licensed naV9 3 fees2:=license na3u Kq
theorem niN7:Licensed naV9 3 fees3:=license na3u Kq
theorem niQ4:Licensed naV9 3 fees4:=license na3u Kq
def naS3:Shape:=⟨5,1,0,1⟩
def ntt8:List Block:=[⟨192,0xc2ee110b36ffdbc95094800000⟩,⟨139,0x89ffe4ab3c1f78590753f40000⟩,⟨53,0x33ef978ed62755de09588c0000⟩,⟨121,0x752becf4e6303698b3dff40000⟩,⟨8,0x7adbd3fbff851944e6b500000⟩,⟨62,0x3b3976bbcd62f35aa3193c0000⟩,⟨1,0xf3796f5a4216bf4160000000⟩,⟨21,0x13f1652fbe723c048ca7c00000⟩,⟨171,0xa041d37a9ce7ea86c634c00000⟩,⟨47,0x2b62c26dbcea9d2b1b8ae00000⟩,⟨63,0x39b631a7b229befa819f800000⟩,⟨7,0x66195668217399bddf3200000⟩,⟨8,0x748fd37a9981f0ad75d800000⟩,⟨67,0x3cb19db0aab099ca8279800000⟩,⟨77,0x450d52ebe20bffd1719da00000⟩,⟨72,0x3fe50d00f490e6ed5c8d200000⟩,⟨43,0x25d9cb07d8c8ac3d1ee1c00000⟩,⟨87,0x4be166b21c3cc49dcd61c00000⟩,⟨105,0x5a56b32d38fc7caf4dc2c00000⟩,⟨51,0x2b64876a0cb04423c04dc40000⟩,⟨82,0x451b6c9d69f303d18d7d1c0000⟩,⟨18,0xf0faa95748f8463715c600000⟩,⟨24,0x14055f071e2d36b48c2ca00000⟩,⟨17,0xe23c120825c690f93e8a00000⟩,⟨101,0x534b5539e4dbb584a294a00000⟩,⟨68,0x3765864974b7300c2ea8540000⟩,⟨23,0x129d0bdde6eb056ce8178c0000⟩,⟨37,0x1dd01a95ccb5e0f5afb1200000⟩,⟨34,0x1b410acc5dd7b562beffc00000⟩,⟨9,0x73110171f2a4bf974fac00000⟩,⟨9,0x72ea79fe03708fa8b79540000⟩,⟨42,0x2164663c44e8f71ff317100000⟩,⟨9,0x720f5414beb0d2a6c11100000⟩,⟨35,0x1ba238cbfc6ba240d9e2cc0000⟩,⟨17,0xd5ef02c429fc8aa813ca00000⟩,⟨17,0xd5667412a0054e7507c840000⟩,⟨36,0x1c225500ebdb5c29fd687c0000⟩,⟨52,0x286011df621e40ade4e3f40000⟩,⟨36,0x1bc5556fade8c5b5cc5e2c0000⟩,⟨17,0xd10065535573f14ce29a00000⟩,⟨27,0x14add0c2870062017822340000⟩,⟨7,0x559009af485c3b16a118c0000⟩,⟨45,0x223ed85a3210c466ad8ee00000⟩,⟨54,0x28caf2623861f236b359240000⟩,⟨54,0x2877142d1b27c5650570f00000⟩,⟨9,0x6b6623920f5a382c256700000⟩,⟨30,0x164f416fe897373aa2ed1c0000⟩,⟨6,0x4732ba1da8895884aad600000⟩,⟨55,0x289ab1542a22c1389c34200000⟩,⟨8,0x5e0cda8c64c83a622f9e00000⟩,⟨28,0x14848d503457ce7f390ae40000⟩,⟨36,0x1a40c3887074d6b869759c0000⟩,⟨46,0x215698f1d8a1a7ca63fd640000⟩,⟨13,0x96131412b33ce34ed5b3c0000⟩,⟨70,0x32306c1aa67d48a310cae00000⟩,⟨55,0x270fa6dcf51bcd5537d8200000⟩,⟨56,0x276f95bc32ab7c943b38000000⟩,⟨11,0x7b4ea239f2b16dd41f1800000⟩,⟨27,0x12dc8e6f49ce8c2db0b9f40000⟩,⟨19,0xd39e596e0d0e11bb078ec0000⟩,⟨37,0x19a5511bb223073b832f640000⟩,⟨10,0x6e80159848d09751f28fc0000⟩,⟨76,0x342428d3bfacbdccfac8b40000⟩,⟨23,0xfa8c932ddc5abeea5908c0000⟩,⟨35,0x17b9052aa722613023aa040000⟩,⟨86,0x39bee1fead06d1e1868c700000⟩,⟨10,0x6aa2338c09f47b2fe0a900000⟩,⟨61,0x286dfacd2da3704f6fbb7c0000⟩,⟨55,0x241faea979f12785b615800000⟩,⟨137,0x58a298d772198b91ebff000000⟩,⟨11,0x708b3b4cc1157fe1e7df40000⟩,⟨40,0x19799e7a7dd344261f4ed00000⟩,⟨141,0x5884fc05fe18682e845fbc0000⟩,⟨41,0x195e46607907492e42a3f40000⟩,⟨143,0x572f21f8f9ef032de6340c0000⟩,⟨8,0x4d17fcdc86d1bfbcf6c800000⟩,⟨23,0xdd17150b50d5d9e5af6400000⟩,⟨169,0x63f772fd8f12d01b6966400000⟩,⟨61,0x2369483ae54fdb7445e1800000⟩,⟨131,0x4adbc98393878c966093000000⟩,⟨41,0x171938b412448f36778f740000⟩,⟨151,0x53ba06f476aa60a6a6fd0c0000⟩,⟨192,0x67733d59bc8e62c3aca4800000⟩,⟨53,0x1bf8ac10b9f7f93661dc000000⟩,⟨139,0x482c2e2b3aa72a1a6ee0800000⟩,⟨67,0x222e34cfc0016f682bf8840000⟩,⟨125,0x3eb9b105eacae9aededbfc0000⟩,⟨192,0x5dbc2fc9f182f0a8daec800000⟩,⟨192,0x5aa187d873f19b98c104800000⟩,⟨85,0x2726228ee684e73e8d66400000⟩,⟨107,0x30719b4e8f83e93aafb6400000⟩,⟨192,0x549ea1d1d47acadccf34800000⟩,⟨27,0xbaa377d706d203ab353740000⟩,⟨52,0x164de779ac4b3bfd66682c0000⟩,⟨113,0x2fbde4d3e8032f1ddd90e00000⟩,⟨192,0x4eddb3fb1500d7773564800000⟩,⟨192,0x4c1582b0ac4239d3097c800000⟩,⟨192,0x495d40570a3901fbf394800000⟩,⟨192,0x46b4bd760760448473ac800000⟩,⟨26,0x95fae0f514a8d5b5c30140000⟩,⟨166,0x3abc1ca2c3aa4da3ad946c0000⟩,⟨192,0x419238cc3cf563fe35dc800000⟩,⟨192,0x3f17d8a22222431477f4800000⟩,⟨192,0x3cac7b2dfffda0d4500c800000⟩,⟨101,0x1ef727174ce948119702a00000⟩,⟨91,0x1b58ca6f5de222bea721e00000⟩,⟨192,0x38020cdf8f91539ac23c800000⟩,⟨192,0x35c29e88b416d2c65c54800000⟩,⟨192,0x339177eeb6e524e58c6c800000⟩,⟨192,0x316e6a9acf474b8ad284800000⟩,⟨192,0x2f594832cd4a0d48ae9c800000⟩,⟨192,0x2d51e27919bbf5b1a0b4800000⟩,⟨192,0x2b580b4cb62d555828cc800000⟩,⟨192,0x296b94a93cf041cec6e4800000⟩,⟨192,0x278c50a6e11895a7fafc800000⟩,⟨192,0x25ba117a6e7bf0764514800000⟩,⟨192,0x23f4a97549b1b6cc252c800000⟩,⟨192,0x223beb057013123c1b44800000⟩,⟨192,0x208fa8b577baf158a75c800000⟩,⟨13,0x225391c11e5c73ada44200000⟩,⟨179,0x1cca7c107da040796f30600000⟩,⟨192,0x1d5be32e7f12cde1818c800000⟩,⟨192,0x1bd4059ba6c18172cfa4800000⟩,⟨192,0x1a57ef70ffb424fab3bc800000⟩,⟨192,0x18e773c81bce800badd4800000⟩,⟨93,0xb8f0d38262e48808d17400000⟩,⟨99,0xbf3589eff87d6b7b0d5400000⟩,⟨192,0x162898f0e0d25412e404800000⟩,⟨192,0x14d9e084a94c352e201c800000⟩,⟨192,0x1396101e740e9e1c7234800000⟩,⟨192,0x125cfb66cec62f705a4c800000⟩,⟨192,0x112e7622dfe14ebc5864800000⟩,⟨192,0x100a543466902692ec7c800000⟩,⟨192,0xef06999bac4a6869694800000⟩,⟨192,0xde08a6dcd328329d6ac800000⟩,⟨192,0xcda8ae8274f360f2cc4800000⟩,⟨192,0xbde3f5ceb51fdc918dc800000⟩,⟨192,0xaeb7c3cd433ddea1af4800000⟩,⟨192,0xa02161535af9f04b30c800000⟩,⟨192,0x921e18ffc41ceab6124800000⟩,⟨192,0x84ab373ad28bf70a53c800000⟩,⟨192,0x77c60a3666488e6ff54800000⟩,⟨192,0x6b6be1edeb707a0ef6c800000⟩,⟨192,0x5f9a10265a3dd30f584800000⟩,⟨192,0x544de86e3707029919c800000⟩,⟨192,0x4a3aeea8569492a36dbe00000⟩,⟨192,0x7b282941c5765f50409800000⟩,⟨192,0x62db3e0621884255df9800000⟩,⟨192,0x4dfe72620a5d195a3e9800000⟩,⟨192,0x3c4ddccb138b068d5d9800000⟩,⟨192,0x2d85c55c76654c1f3c9800000⟩,⟨192,0x2162a5d711fc4c3fdb9800000⟩,⟨192,0x17a129a16b1d891f3a9800000⟩,⟨192,0xffe2dc7ac53a4ed599800000⟩,⟨192,0xa36c0fba5e661da389800000⟩,⟨192,0x6082394cddaa215d79800000⟩,⟨192,0x32fc7903ff267d0369800000⟩,⟨192,0x16b5090bdacd539559800000⟩,⟨192,0x7893deae462c81349800000⟩,⟨192,0x1598681eb7cfd7d39800000⟩,⟨132,0x9d4a768ba3413b8c00000⟩]
theorem na6r:naS3.sound ntt8=true :=Kq
theorem niF8:Licensed naS3 3 fees0:=license na6r Kq
theorem niI5:Licensed naS3 3 fees1:=license na6r Kq
theorem niL2:Licensed naS3 3 fees2:=license na6r Kq
theorem niN9:Licensed naS3 3 fees3:=license na6r Kq
theorem niQ6:Licensed naS3 3 fees4:=license na6r Kq
def naW0:Shape:=⟨4,1,326,0⟩
def ntt9:List Block:=[⟨192,0xc14afe33e6ad73e81c92400000⟩,⟨9,0x8dbdd911a6f2698223dc80000⟩,⟨105,0x6609cb29875b55daeac2f80000⟩,⟨5,0x4cc888c5efac3ee9c0ff80000⟩,⟨37,0x2357fb33e2eeef5478ed700000⟩,⟨14,0xd4bd12d2cea5bbae06b200000⟩,⟨22,0x14cf08abea301797b6d0f80000⟩,⟨110,0x667e18f685878491a42c900000⟩,⟨38,0x22cf9d9a81245b654aca000000⟩,⟨5,0x48ece652c4e10bc9811480000⟩,⟨5,0x48d7336f6b0cb1960ed080000⟩,⟨34,0x1ed19e88240c32f83fed600000⟩,⟨53,0x2f8fb3d199658d94259eb80000⟩,⟨44,0x270b347a0e3333fb676ed80000⟩,⟨78,0x443d4bda74f3836a8dfec00000⟩,⟨17,0xeb55f0d708bc1f3cd7df00000⟩,⟨78,0x42bd554d659ef903ff2c300000⟩,⟨51,0x2afacf65da5c6db3954e000000⟩,⟨10,0x85dea40aa5441185665880000⟩,⟨15,0xc8360802988d010aa2c800000⟩,⟨38,0x1f8072b99ab2e672e626080000⟩,⟨34,0x1bf21b8e1ff89810ebeab00000⟩,⟨41,0x21664a931dc4eae7f769480000⟩,⟨36,0x1d0eceeed6fe3cccaf1d980000⟩,⟨22,0x11a2746df344fedf783b180000⟩,⟨5,0x3feafa4fc011bcac06e000000⟩,⟨5,0x3fd78d0ba109f8dd491480000⟩,⟨26,0x14abdf2f345ff5d37a9cf80000⟩,⟨6,0x4c0819ed3cb42bb5ea7680000⟩,⟨17,0xd6d39c429547839e6e9f00000⟩,⟨3,0x25d1d9e41f8c1e0011f600000⟩,⟨22,0x11481a461c709b97d053f80000⟩,⟨21,0x10691ce4ae8eed0b92da780000⟩,⟨32,0x18d8c334b2472ff1262a600000⟩,⟨21,0x10337ebaaf72ec287681900000⟩,⟨11,0x8740d9a56c6f28ef8fad00000⟩,⟨16,0xc41660026b1ad96c060f00000⟩,⟨33,0x19205eea471f5fa4229f600000⟩,⟨32,0x182c1cc02f4a7169644d600000⟩,⟨1,0xc097a473008d46d540000000⟩,⟨32,0x17fa4a03e49c58103b1b600000⟩,⟨6,0x479924cedc236cf3b2f280000⟩,⟨21,0xf9c39b5d3fe8c916669e00000⟩,⟨34,0x191a69d31d45bbff991fb80000⟩,⟨5,0x3ac84679f9f69c99e55d00000⟩,⟨17,0xc751c16e105d2aa5b21200000⟩,⟨22,0x100b3839f1dafe0e17fe380000⟩,⟨28,0x144b174c0fe96f514b7f400000⟩,⟨27,0x136f738be7d947d24c61b80000⟩,⟨24,0x112aa60765e700fda731980000⟩,⟨34,0x1824e234da23fe142fabc00000⟩,⟨34,0x17f08bc0ad0993573fba100000⟩,⟨23,0x1014422a2da8adbb64b2280000⟩,⟨11,0x7a83e984bc16ae91cfbf00000⟩,⟨23,0xff138326b85c85bdadad80000⟩,⟨6,0x424c7f323ac5e7f13cc700000⟩,⟨37,0x196a1966180b03ab72e5780000⟩,⟨9,0x62564838927393e6dd9c80000⟩,⟨36,0x1871cae41c2b9b46f5cc080000⟩,⟨52,0x22ea955a6a1b4d130f02c00000⟩,⟨6,0x3ffc6a848c3402de18c780000⟩,⟨72,0x2f83925ce51249161d83480000⟩,⟨17,0xb17536c94f42184b4c1f00000⟩,⟨73,0x2f140eaa81d8241d916c880000⟩,⟨24,0xf48e641a3488e6f5180880000⟩,⟨95,0x3b932caafb40ffc14235300000⟩,⟨16,0x9e39d12ccbd7771c29e700000⟩,⟨88,0x35a755d3f81f269378f1180000⟩,⟨19,0xb6c00886678970e5998200000⟩,⟨69,0x28ffc3fbb9d41a17e0a2980000⟩,⟨72,0x29fc6da5656bbaabd35ea80000⟩,⟨105,0x3bcb36922a03fbbe57f0780000⟩,⟨15,0x86788f0c5f6775f6d23200000⟩,⟨192,0x68987fcbedd79bf90d1a400000⟩,⟨35,0x127abbdd304abac51c6f800000⟩,⟨126,0x410e95c0a5d7397de029d00000⟩,⟨31,0xfa85d379d02b6475728f00000⟩,⟨192,0x5df9bc47f1dc2d4dec6a400000⟩,⟨142,0x42404ce052fee5bebe6ef00000⟩,⟨50,0x16af5fc96b75d55598a3500000⟩,⟨150,0x4216a06f47b9b3eae16ad80000⟩,⟨31,0xd4bb1e27200156056a1600000⟩,⟨11,0x4b034b2bb92e462dbae080000⟩,⟨192,0x4f6154e4faaa21eba262400000⟩,⟨192,0x4adb225b7abaf79d830a400000⟩,⟨161,0x3b66ff79f6887bc26184500000⟩,⟨31,0xb17fe81730c55d1d42df00000⟩,⟨192,0x424bf8db833515a03a5a400000⟩,⟨192,0x3e412695cb80ec921102400000⟩,⟨102,0x1f7b3a76356b14934fd4480000⟩,⟨90,0x1ae262d158da2da6e9d5f80000⟩,⟨192,0x36a075915f36c5693452400000⟩,⟨192,0x3308ca9719f1e7ef80fa400000⟩,⟨192,0x2f95b9ffe1fade9d9fa2400000⟩,⟨192,0x2c4663f622bda144104a400000⟩,⟨192,0x2919eb278f8deab352f2400000⟩,⟨192,0x260f74c523a738bbe79a400000⟩,⟨192,0x23262883222ccc2e4e42400000⟩,⟨148,0x192fd14abb003e2472eb100000⟩,⟨44,0x72d5f4e5b296ab693ff300000⟩,⟨192,0x1db3b9c1d29095929192400000⟩,⟨192,0x1b28f33b723c1c256e3a400000⟩,⟨192,0x18bc0ec757ee89641ce2400000⟩,⟨3,0x5e2b53caa8b4917171e00000⟩,⟨189,0x160e155663a9388dac18600000⟩,⟨192,0x1438bfabe7f81a26f032400000⟩,⟨192,0x1220c517bf5aa64c14da400000⟩,⟨192,0x10238cbc36daea5f0b82400000⟩,⟨192,0xe4054eb18c20230542a400000⟩,⟨192,0xc765e797740cc906ed2400000⟩,⟨192,0xac4ecbfac6feb4fdb7a400000⟩,⟨192,0x92b45995a4fc33f1a22400000⟩,⟨192,0x7a8b1656ac87c2eaaca400000⟩,⟨192,0x63c7b060faa00ef0d72400000⟩,⟨192,0x4e5efe0c2abff50c21a400000⟩,⟨192,0x3a45fde456de82448c2400000⟩,⟨192,0x2771d6aa176ef3a216a400000⟩,⟨192,0x15d7d7528360b62cc12400000⟩,⟨162,0x59d5f6cf683c1659c5300000⟩]
theorem na3v:naW0.sound ntt9=true :=Kq
theorem niF9:Licensed naW0 3 fees0:=license na3v Kq
theorem niI6:Licensed naW0 3 fees1:=license na3v Kq
theorem niL3:Licensed naW0 3 fees2:=license na3v Kq
theorem niO0:Licensed naW0 3 fees3:=license na3v Kq
theorem niQ7:Licensed naW0 3 fees4:=license na3v Kq
def naS4:Shape:=⟨1,2,43,0⟩
def ntu0:List Block:=[⟨219,0xdd7bdd05dbf3d2dbf66de00000⟩,⟨312,0x12edaf65e5a20d7e8e341400000⟩,⟨467,0x1aa48d6975632646ff2ada00000⟩,⟨350,0x12af714c0ab8af151836aa00000⟩,⟨445,0x163b72f22cb8fb0b2f67c600000⟩,⟨442,0x14757766b2a9938930bc3200000⟩,⟨388,0x10ae65f0d1283fd484e57200000⟩,⟨370,0xed6d2247ad72d98597e3400000⟩,⟨421,0xfaaf5f808a3a509f665a000000⟩,⟨273,0x97e6e04f17d6b8be89e1800000⟩,⟨330,0xacd8305d6a9bf3c4c8e4800000⟩,⟨445,0xd724315368b81cd2a589400000⟩,⟨352,0x9c39261f2cb55436beb9000000⟩,⟨368,0x96c16f44a0ea76dafb9a800000⟩,⟨659,0xefaf3a2ca95ea2f2e734400000⟩,⟨347,0x6f8283892315a28ed660600000⟩,⟨246,0x4941df90d51a37da679b000000⟩,⟨664,0xaf24b2252d496906b974400000⟩,⟨1500,0x1207ed0b32133896b929f600000⟩,⟨1500,0xa8c80835207d27765fd5e00000⟩,⟨1500,0x52b793c2e1cbd2cacb28600000⟩,⟨1500,0x1c3d5f3b8a06b18a2836e00000⟩,⟨1348,0x3482b4e38427b78901c200000⟩]
theorem na6s:naS4.sound ntu0=true :=Kq
theorem niG0:Licensed naS4 3 fees0:=license na6s Kq
theorem niI7:Licensed naS4 3 fees1:=license na6s Kq
theorem niL4:Licensed naS4 3 fees2:=license na6s Kq
theorem niO1:Licensed naS4 3 fees3:=license na6s Kq
theorem niQ8:Licensed naS4 3 fees4:=license na6s Kq
def naS5:Shape:=⟨1,2,32,1⟩
def ntu1:List Block:=[⟨219,0xdd7b5b178b75210063c7800000⟩,⟨311,0x12de65c8094ff430683f8800000⟩,⟨468,0x1ab36748617e269b6c872000000⟩,⟨350,0x12af321847943107a1162800000⟩,⟨205,0xa731921c2a852d217a85e00000⟩,⟨240,0xbc817153245db1d077b4000000⟩,⟨114,0x56db4062f5e26e1f2e43200000⟩,⟨116,0x56a22287daa81165a5d6800000⟩,⟨212,0x99d7f4a7776d449f1cbf800000⟩,⟨224,0x9c5deb84f19759880a20000000⟩,⟨164,0x6e88f9f2777d5d5401c0800000⟩,⟨208,0x877d0c2ea4c46f765384000000⟩,⟨162,0x65f31d653c0bdadca156600000⟩,⟨191,0x744214863dd36d33d223a00000⟩,⟨231,0x87066ddc738aaa400f96000000⟩,⟨273,0x97e5a4e49864fd4dc485000000⟩,⟨331,0xad5ad50d1d14f97ee6d0800000⟩,⟨444,0xd6a85bc236077c6652a2800000⟩,⟨353,0x9cae8106f8ac7b4b526e000000⟩,⟨368,0x96c44b35b79ac55e8726000000⟩,⟨493,0xb6dec96f14f4a83b0a26e00000⟩,⟨168,0x3989c80e21b8be019636000000⟩,⟨184,0x3c55d56524d426a2d36a000000⟩,⟨163,0x332952b79f86e0b2b66f200000⟩,⟨64,0x1382f276ba666aa9d628000000⟩,⟨65,0x137cfffc03b1123ba79c600000⟩,⟨117,0x224165505643e505db7fa00000⟩,⟨665,0xaf676b3cfa18bd5ac286000000⟩,⟨1387,0x10f68ffc1a24277c84d86000000⟩,⟨1500,0xb0b88297f0f29876ec9c000000⟩,⟨1500,0x582bc590b89743542c12000000⟩,⟨1500,0x1f50647ad26c17e00674000000⟩,⟨1456,0x42b296e743d4ef44004000000⟩]
theorem na6t:naS5.sound ntu1=true :=Kq
theorem niG1:Licensed naS5 3 fees0:=license na6t Kq
theorem niI8:Licensed naS5 3 fees1:=license na6t Kq
theorem niL5:Licensed naS5 3 fees2:=license na6t Kq
theorem niO2:Licensed naS5 3 fees3:=license na6t Kq
theorem niQ9:Licensed naS5 3 fees4:=license na6t Kq
def naS6:Shape:=⟨1,2,21,2⟩
def ntu2:List Block:=[⟨219,0xdd7ad33ed9620c0d9cf04c0000⟩,⟨311,0x12de3f71b95b4b1964490400000⟩,⟨467,0x1aa4ee424d9763ca830dd860000⟩,⟨350,0x12af90bb68f1f2263bfe2420000⟩,⟨205,0xa7344f5723000e0f3a6cfc0000⟩,⟨240,0xbc84165726c086bacdddb00000⟩,⟨230,0xad7f71fdaacbdc5ca70a680000⟩,⟨212,0x99d9846321e30152c870ac0000⟩,⟨224,0x9c5f4a5cac97ef0f6c66e00000⟩,⟨164,0x6e89d617dd0e9437382acc0000⟩,⟨209,0x88218e8d470e5dba6128100000⟩,⟨161,0x65503cce90a759633a3ca00000⟩,⟨191,0x7442d1dcaa83e6aa8ea5400000⟩,⟨231,0x8707498c96587a9d47b1680000⟩,⟨273,0x97e6ab48ee2b42b689f3300000⟩,⟨331,0xad5c2f5262d9b7483fe0e40000⟩,⟨444,0xd6aa8789512f2d3181bb840000⟩,⟨353,0x9cb0a2e94f336d1ee221e00000⟩,⟨369,0x972b86df0815b1bee34eb00000⟩,⟨492,0xb67ea91e1ce1e7b5cc72f40000⟩,⟨168,0x398b82f6d932393303fd480000⟩,⟨184,0x3c57dc142feb350ae38b180000⟩,⟨164,0x3379ecaf81428b24d2e05c0000⟩,⟨64,0x13826ffd71995e6250d3400000⟩,⟨64,0x133066c1e9f4c164e503400000⟩,⟨39,0xb899684691739aeb7da880000⟩,⟨79,0x17031bb4925a7919b233b00000⟩,⟨664,0xaf270b7a4ca867e2b8df980000⟩,⟨1389,0x10fcfcc1168b4f4cb8b6f9c0000⟩,⟨1500,0xb0afbc438f06eb8534d78c0000⟩,⟨1500,0x58299b77a17ad30f263a0c0000⟩,⟨1500,0x1f4f64a36e5f5b9784f74c0000⟩,⟨1455,0x42a1fbb4cecd2a24c71f00000⟩]
theorem na6u:naS6.sound ntu2=true :=Kq
theorem niG2:Licensed naS6 3 fees0:=license na6u Kq
theorem niI9:Licensed naS6 3 fees1:=license na6u Kq
theorem niL6:Licensed naS6 3 fees2:=license na6u Kq
theorem niO3:Licensed naS6 3 fees3:=license na6u Kq
theorem niR0:Licensed naS6 3 fees4:=license na6u Kq
def naS7:Shape:=⟨1,2,10,3⟩
def ntu3:List Block:=[⟨530,0x20b5b8c4d4dcae99c2733c40000⟩,⟨467,0x1aa46a992c0ccff5632c8f20000⟩,⟨349,0x12a1b395a8da624facde61e0000⟩,⟨445,0x163b7ee16838400ab50ae2c0000⟩,⟨441,0x1469d5d11bfde952f13cd680000⟩,⟨388,0x10aed16bc75fd50b31e9a040000⟩,⟨370,0xed720d9b994721b2f16be40000⟩,⟨421,0xfab42dfd45a4e7bd20393c0000⟩,⟨274,0x9874932332888b17191baa0000⟩,⟨330,0xacd340ff49099f2ed52f1a0000⟩,⟨444,0xd6a91e6bb795a194fa92e40000⟩,⟨352,0x9c3f8903663c91b959afa00000⟩,⟨369,0x972e0be63c7c5bed822b980000⟩,⟨660,0xf008dfd1a3edc2e8b41f440000⟩,⟨347,0x6f7fead32006a721adf0c40000⟩,⟨246,0x4941518991ace07fe0fc1e0000⟩,⟨664,0xaf283da612fdeb859574b80000⟩,⟨1500,0x1209cd662b13c2e554179dc0000⟩,⟨1500,0xa8f5dd56c8b667dc4923fc0000⟩,⟨1500,0x52e19a7a487254698d545c0000⟩,⟨1500,0x1c5544764db199192302fc0000⟩,⟨1349,0x34ce7ca6bd7567337a3160000⟩]
theorem na6v:naS7.sound ntu3=true :=Kq
theorem niG3:Licensed naS7 3 fees0:=license na6v Kq
theorem niJ0:Licensed naS7 3 fees1:=license na6v Kq
theorem niL7:Licensed naS7 3 fees2:=license na6v Kq
theorem niO4:Licensed naS7 3 fees3:=license na6v Kq
theorem niR1:Licensed naS7 3 fees4:=license na6v Kq
def naS8:Shape:=⟨1,2,0,4⟩
def ntu4:List Block:=[⟨528,0x20967cf4cc42ca22faa04000000⟩,⟨815,0x2d37c914fcbfa3a068144000000⟩,⟨883,0x2a7f6eee8cd72e2b94169000000⟩,⟨756,0x1f7024d1c40a9f94c6dfd000000⟩,⟨692,0x1916d2728c5ae35b8aca1000000⟩,⟨773,0x182fe64eb8dee4e908051000000⟩,⟨719,0x1328d8f803b6dd7c24f9c000000⟩,⟨658,0xef4f4e054411275ba0f4000000⟩,⟨592,0xb87444ac8d5262cd3d94000000⟩,⟨663,0xaee5f033bc7a74553c0a000000⟩,⟨1500,0x1208be9a37f0dcce2d1b7000000⟩,⟨1500,0xa8e04208360b687e689b000000⟩,⟨1500,0x52e6c6f48faf811b101f000000⟩,⟨1500,0x1c75c3dde4ac4f03a543000000⟩,⟨1367,0x362be76a3a7ae69976a000000⟩]
theorem na6w:naS8.sound ntu4=true :=Kq
theorem niG4:Licensed naS8 3 fees0:=license na6w Kq
theorem niJ1:Licensed naS8 3 fees1:=license na6w Kq
theorem niL8:Licensed naS8 3 fees2:=license na6w Kq
theorem niO5:Licensed naS8 3 fees3:=license na6w Kq
theorem niR2:Licensed naS8 3 fees4:=license na6w Kq
end
section
theorem from_prices{M f:ℕ}{L:Layers (value M)}{r:Bin}{l:List Bin}
  {fees:List (ℕ×ℕ)}{s:ℕ}
  (h₀:(1024,f)∈fees)
  (h:(r::l).all (fun i=>decide (i.k=0∨(i.k,i.fee)∈fees))=true)
  (ht:Ticketed L (Iris71.Geo.Prices f (r::l)) s):Ticketed L (available fees) s:=by
 obtain⟨k,b,h₁,h₂⟩:=ht
 refine⟨k,b,?_,h₂⟩
 rcases h₁ with ⟨rfl,rfl⟩|⟨a,ha,hk,rfl,rfl⟩
 · exact h₀
 exact(of_decide_eq_true (List.all_eq_true.mp h a ha)).resolve_left hk.ne'
theorem approved0{L:Layers (value 11912438)}{s:ℕ}
  (h:Ticketed L (Iris71.Geo.Prices 6199157 (b0_0::lane0)) s):
  Ticketed L (available fees0) s:=
 from_prices Kq Kq h
theorem approved1{L:Layers (value 12176043)}{s:ℕ}
  (h:Ticketed L (Iris71.Geo.Prices 6292167 (b1_0::lane1)) s):
  Ticketed L (available fees1) s:=
 from_prices Kq Kq h
theorem approved2{L:Layers (value 12559854)}{s:ℕ}
  (h:Ticketed L (Iris71.Geo.Prices 6413170 (b2_0::lane2)) s):
  Ticketed L (available fees2) s:=
 from_prices Kq Kq h
theorem approved3{L:Layers (value 12113000)}{s:ℕ}
  (h:Ticketed L (Iris71.Geo.Prices 6199157 (b3_0::lane3)) s):
  Ticketed L (available fees3) s:=
 from_prices Kq Kq h
theorem approved4{L:Layers (value 13706000)}{s:ℕ}
  (h:Ticketed L (Iris71.Geo.Prices 6199157 (b4_0::lane4)) s):
  Ticketed L (available fees4) s:=
 from_prices Kq Kq h
end
end Iris71.Certificate.Corridor
noncomputable section
namespace Iris71.Certificate.Corridor
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Geo Iris71.Geo.DivisorBox
open scoped Classical
section
def tuned:Fin 2→ℕ:= ![3119999,276799]
variable{N:Net Ω (Fin 5)}{G C s w M h j n D b₀ u v α β:ℕ}{t:ℚ}
variable{rows:Layers (value M)}{H F:R}{V:System}
variable{fees:List (ℕ×ℕ)}{p:Shape}
local notation "unitC" => Atlas71.Physical.factor
structure Meter(N:Net Ω (Fin 5)) (h b₀:ℕ) {M:ℕ}
  (rows:Layers (value M)):Prop where
 pos:0<h
 step:0<b₀
 scale:rows.scale=(3*h*88024:ℕ)
 box:∀i,N.V i≤boxSpace slots Ω 88021 28892 tuned
 ceiling:∀i<rows.n,b₀*(i+1)≤N.T
 rank:∀i<rows.n,rows.R i≤allowed (finrank Ω (N.V (b₀*(i+1))))
theorem tuned_price(hh:Heavy H u v α β)(hn:H≠0)
  (hs:V≤boxSpace slots Ω 88021 28892 tuned)
  (hd:∀f∈V,H^n∣f)(hv:V≠ ⊥):
  Shape.fits ⟨u,v,α,β⟩ n=true∧finrank Ω V≤Shape.room ⟨u,v,α,β⟩ n:=by
 obtain⟨f,hf,hf0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hv
 obtain⟨hx,hy,hz⟩:=(box_mem slots).mp (factorBox (hd _ hf) hf0 (hs hf))
 obtain⟨hd₁,hd₂,hd₃⟩:=hh.lower hn n
 refine⟨decide_eq_true ⟨hd₁.trans hx,hd₂.trans hy,(hd₃ 0).trans (hz 0),(hd₃ 1).trans (hz 1)⟩,?_⟩
 let A₀:=fun i=>tuned i-n*(![α,β] i)
 let W:=boxSpace slots Ω (88021-n*u) (28892-n*v) A₀
 have hw:Module.Finite Ω W:=(box_good slots Ω _ _ A₀).2
 have le:V≤W.map (LinearMap.mulLeft Ω (H^n)):=by
  intro p hp
  obtain⟨q,rfl⟩:=hd p hp
  have hq:=(shrink slots (pow_ne_zero _ hn) hx hy hz).mp (hs hp)
  exact⟨q,box_incl slots (Nat.sub_le_sub_left hd₁ _) (Nat.sub_le_sub_left hd₂ _)
   (fun i=>Nat.sub_le_sub_left (hd₃ i) _) hq,rfl⟩
 refine(Submodule.finrank_mono le).trans ((Submodule.finrank_map_le _ _).trans ?_)
 have ht:=fold_rank slots Ω (88021-n*u) (28892-n*v) A₀
 rw[Fin.prod_univ_two] at ht
 exact ht
theorem Meter.forces(m:Meter N h b₀ rows)
  (hf:Force N (value (s+215100)*unitC (3*h*b₀)) D H)
  (hd:D≤b₀*(w*h))(hh:Heavy H p.u p.v p.a p.b):
  Forces rows s h w p:=by
 intro i hi hr j hj
 have hd₁:(j:ℚ)*D≤j*(b₀*(w*h:ℕ):ℕ):=
  mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (Nat.cast_nonneg _)
 have hd₂:value (s+215100)*unitC (3*h*b₀)+(j:ℚ)*D<(↑(b₀*(i+1):ℕ):ℚ):=by
  refine(add_le_add le_rfl hd₁).trans_lt ?_
  rw[m.scale] at hj
  have hh':=mul_lt_mul_of_pos_left hj (show 0<(b₀:ℚ) by exact_mod_cast m.step)
  unfold Atlas71.Physical.factor
  push_cast at hh' ⊢
  linarith only[hh']
 have hrank:=m.rank i hi
 have hn:N.V (b₀*(i+1))≠ ⊥ := by
  intro he
  rw[he,finrank_bot,allowed,Nat.cast_zero,mul_zero,zero_div] at hrank
  exact hr.not_ge hrank
 obtain⟨he,hb⟩:=tuned_price hh hf.1 (m.box _) (hf.2 _ (m.ceiling i hi) j hd₂) hn
 exact⟨he,hrank.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
  (Nat.cast_le.mpr hb) (by norm_num)) (Nat.cast_nonneg _))⟩
theorem Meter.exclude(m:Meter N h b₀ rows)(ht:Ticketed rows (available fees) s)
  (hd:D≤b₀*(w*h))(hf:Force N (value (s+215100)*unitC (3*h*b₀)) D H)
  (hp:Licensed p w fees):¬ Heavy H p.u p.v p.a p.b:=
 fun hh=>hp.excludes m.pos m.scale ht (m.forces hf hd hh)
theorem Meter.enhanced_forces(m:Meter N h b₀ rows)
  (pr:Presented N (3*h*b₀))(hs:value (s+215100)*88024<6499)
  (hf:Force N (value (s+215100)*unitC (3*h*b₀)) (3*h*b₀) H)
  (hy:wt (idxF slots) H=1)(hh:Heavy H p.u p.v p.a p.b):
  EnhancedForces rows s h 3 p:=by
 intro i hi hr j hj
 rw[m.scale] at hj
 have hstep:0<(b₀:ℚ):=by exact_mod_cast m.step
 have hd:value (s+215100)*unitC (3*h*b₀)+(j:ℚ)*(3*h*b₀:ℕ)<(↑(b₀*(i+1):ℕ):ℚ):=by
  have hh':=mul_lt_mul_of_pos_left hj hstep
  unfold Atlas71.Physical.factor
  push_cast at hh' ⊢
  linarith only[hh']
 have hl:Shape.bump (j+1)≤j:=by
  unfold Shape.bump
  split<;>omega
 have hg:0<Shape.bump (j+1)→value (s+215100)*unitC (3*h*b₀)<(j:ℚ)*(3*h*b₀:ℕ):=by
  intro hj'
  have he:6499≤(j:ℚ):=by
   exact_mod_cast (show 6499≤j by unfold Shape.bump at hj';split at hj'<;>omega)
  have hC:0<((3*h*b₀:ℕ):ℚ):=by
   have:=m.pos
   have:=m.step
   positivity
  have hu:=mul_lt_mul_of_pos_right (hs.trans_le he) hC
  unfold Atlas71.Physical.factor
  push_cast at hu ⊢
  linarith only[hu]
 obtain⟨W,hw,hdW,hx,hy',hz⟩:=pr.boost hf hy hl hg (m.ceiling i hi) hd
 let q:Shape:=⟨(j+1)*p.u+Shape.bump (j+1),(j+1)*p.v+Shape.bump (j+1),
  (j+1)*p.a,(j+1)*p.b⟩
 have hh':Heavy W q.u q.v q.a q.b:=by
  refine⟨(Nat.add_le_add_right (Nat.mul_le_mul_left _ hh.1) _).trans hx,
   (Nat.add_le_add_right (Nat.mul_le_mul_left _ hh.2.1) _).trans hy',?_,?_⟩
  · exact(Nat.mul_le_mul_left _ hh.2.2.1).trans (hz 0)
  exact(Nat.mul_le_mul_left _ hh.2.2.2).trans (hz 1)
 have hrank:=m.rank i hi
 have hn:N.V (b₀*(i+1))≠ ⊥ := by
  intro he
  rw[he,finrank_bot,allowed,Nat.cast_zero,mul_zero,zero_div] at hrank
  exact hr.not_ge hrank
 obtain⟨he,hb⟩:=tuned_price (n:=1) hh' hw (m.box _)
  (fun f h=>by rw[pow_one];exact hdW f h) hn
 constructor
 · simpa only[Shape.fits,Shape.fastFits,q,one_mul] using he
 have hb':finrank Ω (N.V (b₀*(i+1)))≤p.fastRoom (j+1):=by
  simpa only[Shape.room,Shape.fastRoom,q,one_mul,Nat.sub_sub] using hb
 exact hrank.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
  (Nat.cast_le.mpr hb') (by norm_num)) (Nat.cast_nonneg _))
theorem Meter.enhanced_exclude(m:Meter N h b₀ rows)(pr:Presented N (3*h*b₀))
  (hs:value (s+215100)*88024<6499)(ht:Ticketed rows (available fees) s)
  (hf:Force N (value (s+215100)*unitC (3*h*b₀)) (3*h*b₀) H)
  (hp:EnhancedLicensed p 3 fees)
  (cut:¬ Heavy H naH5.u naH5.v naH5.a naH5.b)
  (hu:naH5.u≤p.u)(hv:1≤p.v):¬ Heavy H p.u p.v p.a p.b:=by
 intro hh
 have hy:wt (idxF slots) H=1:=by
  simp only[naH5] at cut hu
  unfold Heavy at hh cut
  omega
 exact hp.excludes m.pos m.scale ht (m.enhanced_forces (p:=p) pr hs hf hy hh)
end
section
variable{N:Net Ω (Fin 5)}{G C s w M h j n D b₀:ℕ}{t:ℚ}
variable{rows:Layers (value M)}{H F:R}
variable{fees:List (ℕ×ℕ)}{p:Shape}
local notation "unitC" => Atlas71.Physical.factor
structure Rates(w:ℕ) (fees:List (ℕ×ℕ)):Prop where
 cut0:Licensed shape0 w fees
 cut1:Licensed shape1 w fees
 cut2:Licensed shape2 w fees
 cut3:Licensed shape3 w fees
 cut4:Licensed shape4 w fees
 cut5:Licensed shape5 w fees
 cut6:Licensed shape6 w fees
 cut7:Licensed shape7 w fees
 cut8:Licensed shape8 w fees
 cut9:Licensed shape9 w fees
 cut10:Licensed naR7 w fees
 cut11:Licensed naR8 w fees
 cut12:Licensed naR9 w fees
 cut13:Licensed naS0 w fees
 cut14:Licensed naS1 3 fees
 cut15:Licensed naS2 3 fees
 cut16:Licensed naH5 3 fees
 cut17:Licensed naV7 3 fees
 cut18:Licensed naV8 3 fees
 cut19:Licensed naV9 3 fees
 cut20:Licensed naS3 3 fees
 cut21:Licensed naW0 3 fees
 cut22:Licensed naS4 3 fees
 cut23:Licensed naS5 3 fees
 cut24:Licensed naS6 3 fees
 cut25:Licensed naS7 3 fees
 cut26:Licensed naS8 3 fees
structure Bounded(N:Net Ω (Fin 5)) (t:ℚ) (G C:ℕ):Prop where
 weights:Weigh N G C
 rich:∃i≤N.T,t<(i:ℚ)∧ ∃f∈N.V i,f≠0∧SmallFactor f
 stationary:∀{F},Force N t G F→staticFee slots F<110/10
 moving:∀{F},Force N t C F→ Slim F
theorem Meter.bounded(m:Meter N h b₀ rows)(ht:Ticketed rows (available fees) s)
  (hd:G≤b₀*(w*h))(rate:Rates w fees)(hq:Weigh N G (3*h*b₀)):
  Bounded N (value (s+215100)*unitC (3*h*b₀)) G (3*h*b₀):=by
 refine⟨hq,?_,?_,?_⟩
 · by_contra he
   apply rate.cut0.excludes m.pos m.scale ht
   intro i hi hr j hj
   rw[m.scale] at hj
   have ht':value (s+215100)*unitC (3*h*b₀)<(↑(b₀*(i+1):ℕ):ℚ):=by
    have hj':=(le_add_of_nonneg_right (show 0≤(j:ℚ)*(w*h:ℕ) by positivity)).trans_lt hj
    have hh':=mul_lt_mul_of_pos_left hj' (show 0<(b₀:ℚ) by exact_mod_cast m.step)
    unfold Atlas71.Physical.factor
    push_cast at hh' ⊢
    linarith only[hh']
   have hn:N.V (b₀*(i+1))≠ ⊥ := by
    intro h₁
    have he':=m.rank i hi
    rw[h₁,finrank_bot,allowed,Nat.cast_zero,mul_zero,zero_div] at he'
    exact hr.not_ge he'
   obtain⟨f,hf,hne⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hn
   exfalso
   apply he
   refine⟨_,m.ceiling i hi,ht',f,hf,hne,?_⟩
   obtain⟨a,b,c⟩:=(box_mem slots).mp (m.box _ hf)
   apply(box_mem slots).mpr
   refine⟨a,b,fun k=>(c k).trans ?_⟩
   fin_cases k<;>decide
 · intro F hf
   have cut0:=m.exclude ht hd hf rate.cut0
   have cut1:=m.exclude ht hd hf rate.cut1
   have cut2:=m.exclude ht hd hf rate.cut2
   have cut3:=m.exclude ht hd hf rate.cut3
   have cut4:=m.exclude ht hd hf rate.cut4
   have cut5:=m.exclude ht hd hf rate.cut5
   have cut6:=m.exclude ht hd hf rate.cut6
   have cut7:=m.exclude ht hd hf rate.cut7
   have cut8:=m.exclude ht hd hf rate.cut8
   have cut9:=m.exclude ht hd hf rate.cut9
   have cut10:=m.exclude ht hd hf rate.cut10
   have cut11:=m.exclude ht hd hf rate.cut11
   have cut12:=m.exclude ht hd hf rate.cut12
   have cut13:=m.exclude ht hd hf rate.cut13
   simp only[shape0,shape1,shape2,shape3,shape4,shape5,shape6,shape7,shape8,shape9,naR7,naR8,naR9,naS0] at cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7 cut8 cut9 cut10 cut11 cut12 cut13
   rw[staticFee,jetArea,div_lt_iff₀ (by norm_num)]
   suffices 10*jetCoef (wt (jetF slots) F) (wt (idxF slots) F)<110*88024^2 by
    rw[div_mul_eq_mul_div,lt_div_iff₀ (by norm_num),mul_comm]
    exact_mod_cast this
   unfold jetCoef
   unfold Heavy at *
   norm_num
   omega
 intro F hf
 have he:3*h*b₀≤b₀*(3*h):=by rw[Nat.mul_comm b₀]
 have cut14:=m.exclude ht he hf rate.cut14
 have cut15:=m.exclude ht he hf rate.cut15
 have cut16:=m.exclude ht he hf rate.cut16
 have cut17:=m.exclude ht he hf rate.cut17
 have cut18:=m.exclude ht he hf rate.cut18
 have cut19:=m.exclude ht he hf rate.cut19
 have cut20:=m.exclude ht he hf rate.cut20
 have cut21:=m.exclude ht he hf rate.cut21
 have cut22:=m.exclude ht he hf rate.cut22
 have cut23:=m.exclude ht he hf rate.cut23
 have cut24:=m.exclude ht he hf rate.cut24
 have cut25:=m.exclude ht he hf rate.cut25
 have cut26:=m.exclude ht he hf rate.cut26
 simp only[naS1,naS2,naH5,naV7,naV8,naV9,naS3,naW0,naS4,naS5,naS6,naS7,naS8] at cut14 cut15 cut16 cut17 cut18 cut19 cut20 cut21 cut22 cut23 cut24 cut25 cut26
 have hindex:wt (idxF slots) F≤2*wt (jetF slots) F:=by
  apply Finset.sup_le
  intro e he
  have hle:jetF slots e≤wt (jetF slots) F:=Finset.le_sup (f:=jetF slots) he
  refine le_trans ?_ (Nat.mul_le_mul_left 2 hle)
  unfold idxF jetF
  omega
 unfold Heavy at *
 constructor<;>omega
variable{P:Ideal R}{A₀:Finset (Ideal R)}{φ:Ideal R→R}
theorem early_small(he:Early N t P)(th:Bounded N t G C)
  (h:P=Ideal.span {F}):SmallFactor F:=by
 obtain⟨i,hi,hb,f,hf,hn,hs⟩:=th.rich
 have hm:=N.vanish (I:=P) hi (Nat.cast_lt.mp (he.2.2.trans_lt hb)) hf
 rw[h,Ideal.mem_span_singleton] at hm
 exact factorBox hm hn hs
theorem stationary_sum(hs:Iris71.Geo.DivisorBox.Roots A₀ φ)(he:∀P∈A₀,Early N t P)(th:Bounded N t G C):
  staticFee slots (∏P∈A₀,φ P)<110/10:=by
 apply th.stationary
 apply hs.force
 intro P hP
 have hp:=hs.prime P hP
 have hx:=hs.span P hP
 have hl:=he P hP
 obtain⟨i,hi⟩:=factor_deriv (early_small hl th hx) hp
 exact force_one th.weights.valid hl.1 hp hx hl.2.2 ⟨i,hi,th.weights.high i⟩
theorem travelling_sum(hs:Iris71.Geo.DivisorBox.Roots A₀ φ)(he:∀P∈A₀,Early N t P)(th:Bounded N t G C)
  (hm:∀P∈A₀, ¬ Fixed (φ P)):Slim (∏P∈A₀,φ P):=by
 apply th.moving
 apply hs.force
 intro P hP
 have hx:=hs.span P hP
 have hl:=he P hP
 obtain⟨i,hi,hw⟩:=moving_deriv th.weights (early_small hl th hx) (hm _ hP)
 exact force_one th.weights.valid hl.1 (hs.prime P hP) hx hl.2.2 ⟨i,hi,hw.le⟩
theorem charges0:Rates 48 fees0:=⟨
 niE5,niE6,niF7,niG5,niG6,
 niG7,niG8,niG9,niH0,niH1,
 niE7,niE8,niE9,niF0,niF1,
 niF2,niF3,niF4,niF5,niF6,
 niF8,niF9,
 niG0,niG1,niG2,niG3,niG4⟩
theorem bounds0{L:Layers (value 11912438)}
  (m:Meter N h b₀ L)(hd:G≤b₀*(48*h))(q:Weigh N G (3*h*b₀))
  (hL:Focus N firstProjection.π fourSlots (rest firstProjection.o Atlas71.Physical.Revised.limits) (unitC (3*h*b₀)) 4 L)
  (hR:Focus N secondProjection.π fourSlots (rest secondProjection.o Atlas71.Physical.Revised.limits) (unitC (3*h*b₀)) 4 L):
  ∃i j,Located N (3*h*b₀) L (Prices 6199157 (b0_0::lane0)) (b0_0::lane0) i j ∧
   Bounded N (value (j.gap+215100)*unitC (3*h*b₀)) G (3*h*b₀):=by
 obtain⟨i,j,a⟩:=locate first0 route0 hL hR
 exact⟨i,j,a,m.bounded (approved0 a.good) hd charges0 q⟩
theorem charges1:Rates 52 fees1:=⟨
 niH2,niH3,niI4,niJ2,niJ3,
 niJ4,niJ5,niJ6,niJ7,niJ8,
 niH4,niH5,niH6,niH7,niH8,
 niH9,niI0,niI1,niI2,niI3,
 niI5,niI6,
 niI7,niI8,niI9,niJ0,niJ1⟩
theorem bounds1{L:Layers (value 12176043)}
  (m:Meter N h b₀ L)(hd:G≤b₀*(52*h))(q:Weigh N G (3*h*b₀))
  (hL:Focus N firstProjection.π fourSlots (rest firstProjection.o Atlas71.Physical.Revised.limits) (unitC (3*h*b₀)) 4 L)
  (hR:Focus N secondProjection.π fourSlots (rest secondProjection.o Atlas71.Physical.Revised.limits) (unitC (3*h*b₀)) 4 L):
  ∃i j,Located N (3*h*b₀) L (Prices 6292167 (b1_0::lane1)) (b1_0::lane1) i j ∧
   Bounded N (value (j.gap+215100)*unitC (3*h*b₀)) G (3*h*b₀):=by
 obtain⟨i,j,a⟩:=locate first1 route1 hL hR
 exact⟨i,j,a,m.bounded (approved1 a.good) hd charges1 q⟩
theorem charges2:Rates 53 fees2:=⟨
 niJ9,niK0,niL1,niL9,niM0,
 niM1,niM2,niM3,niM4,niM5,
 niK1,niK2,niK3,niK4,niK5,
 niK6,niK7,niK8,niK9,niL0,
 niL2,niL3,
 niL4,niL5,niL6,niL7,niL8⟩
theorem bounds2{L:Layers (value 12559854)}
  (m:Meter N h b₀ L)(hd:G≤b₀*(53*h))(q:Weigh N G (3*h*b₀))
  (hL:Focus N firstProjection.π fourSlots (rest firstProjection.o Atlas71.Physical.Revised.limits) (unitC (3*h*b₀)) 4 L)
  (hR:Focus N secondProjection.π fourSlots (rest secondProjection.o Atlas71.Physical.Revised.limits) (unitC (3*h*b₀)) 4 L):
  ∃i j,Located N (3*h*b₀) L (Prices 6413170 (b2_0::lane2)) (b2_0::lane2) i j ∧
   Bounded N (value (j.gap+215100)*unitC (3*h*b₀)) G (3*h*b₀):=by
 obtain⟨i,j,a⟩:=locate first2 route2 hL hR
 exact⟨i,j,a,m.bounded (approved2 a.good) hd charges2 q⟩
theorem charges3:Rates 49 fees3:=⟨
 niM6,niM7,niN8,niO6,niO7,
 niO8,niO9,niP0,niP1,niP2,
 niM8,niM9,niN0,niN1,niN2,
 niN3,niN4,niN5,niN6,niN7,
 niN9,niO0,
 niO1,niO2,niO3,niO4,niO5⟩
theorem bounds3{L:Layers (value 12113000)}
  (m:Meter N h b₀ L)(hd:G≤b₀*(49*h))(q:Weigh N G (3*h*b₀))
  (hL:Focus N firstProjection.π fourSlots (rest firstProjection.o Atlas71.Physical.Revised.limits) (unitC (3*h*b₀)) 4 L)
  (hR:Focus N secondProjection.π fourSlots (rest secondProjection.o Atlas71.Physical.Revised.limits) (unitC (3*h*b₀)) 4 L):
  ∃i j,Located N (3*h*b₀) L (Prices 6199157 (b3_0::lane3)) (b3_0::lane3) i j ∧
   Bounded N (value (j.gap+215100)*unitC (3*h*b₀)) G (3*h*b₀):=by
 obtain⟨i,j,a⟩:=locate first3 route3 hL hR
 exact⟨i,j,a,m.bounded (approved3 a.good) hd charges3 q⟩
theorem charges4:Rates 34 fees4:=⟨
 niP3,niP4,niQ5,niR3,niR4,
 niR5,niR6,niR7,niR8,niR9,
 niP5,niP6,niP7,niP8,niP9,
 niQ0,niQ1,niQ2,niQ3,niQ4,
 niQ6,niQ7,
 niQ8,niQ9,niR0,niR1,niR2⟩
theorem bounds4{L:Layers (value 13706000)}
  (m:Meter N h b₀ L)(hd:G≤b₀*(34*h))(q:Weigh N G (3*h*b₀))
  (hL:Focus N firstProjection.π fourSlots (rest firstProjection.o Atlas71.Physical.Revised.limits) (unitC (3*h*b₀)) 4 L)
  (hR:Focus N secondProjection.π fourSlots (rest secondProjection.o Atlas71.Physical.Revised.limits) (unitC (3*h*b₀)) 4 L):
  ∃i j,Located N (3*h*b₀) L (Prices 6199157 (b4_0::lane4)) (b4_0::lane4) i j ∧
   Bounded N (value (j.gap+215100)*unitC (3*h*b₀)) G (3*h*b₀):=by
 obtain⟨i,j,a⟩:=locate first4 route4 hL hR
 exact⟨i,j,a,m.bounded (approved4 a.good) hd charges4 q⟩
end
end Iris71.Certificate.Corridor
end
namespace Iris71.Certificate
open Finset
namespace JointPlan
def clockRow(n S T₀ d mode s δ b v denom z a T u c D:ℕ)(P:ℕ→ℕ)
  (l r t q:ℕ):Bool:=
 if t=3 then
  let h:=decode s mode a T z l q
  timedTest mode n S T₀ s δ b v denom z (a+h.extra) T (width q) h.p h.p₂ h.p₃ h.u h.v h.f l
 else moveTest d S a T u c D P l r t q
def clockCost (S z a T D : ℕ) (R P «X» : ℕ → ℕ) (l r t q : ℕ) : ℕ :=
 if t = 3 then min (diff «X» l r) ((r-l)*width q)
 else moveCost S z a T D R P «X» l r t q
def clockCheck (n S M T₀ d mode s δ b v denom z a T u c D plan : ℕ) (R P «X» : ℕ → ℕ) : Bool :=
 runCheck n M plan (clockRow n S T₀ d mode s δ b v denom z a T u c D P) (clockCost S z a T D R P «X»)
variable{ι:Type}{I:Finset ι}{weight t N:ι→ℚ}
variable {n S M T₀ mode s δ b v denom z a T u c D plan : ℕ} {R P «X» : ℕ → ℕ}
variable{F:Motion}{Q W:ℚ}{L:Layers (rat S M)}
theorem clockCheck.sound
  (H:F.Together mode L I weight t N (rat S T₀) (rat S s) (rat S δ) (rat S b) Q)
  (hX : PayTable L n S «X») (hR : Roots n S F.dim R P)
  (hS:S=100000000)(hs:0<s)(hδ:0<δ)(hδs:δ≤ s)(hb:0<b)(hr:0<denom)
  (hQ:rat denom v≤Q)(hRate:MotionRate F W (rat S a) (rat S T))
  (h : clockCheck n S M T₀ F.dim mode s δ b v denom z a T u c D plan R P «X» = true) :
  AtMass I weight t W (rat S z):=by
 intro J hJ hp hw
 by_contra! hz
 have h₁:=fun i hi=>H.nonneg i (hJ hi)
 have h₂:=fun i hi=>H.price i (hJ hi)
 have hv:Moving L F.dim (mean J weight t) (rat S a) (rat S T):=
  fun i hi hiR=>(H.source.layer J hJ hp i hi hiR).moving hRate h₁ hw h₂
 have hm:=moving_increase hv hz.le
 apply(L.integrate_density (rat_nonneg _ _) hR.count).not_gt
 apply runCheck.sound hR.scale _ h
 intro l r k q hlr hbound ht
 unfold clockRow at ht
 unfold clockCost
 by_cases hk:k=3
 · rw[ite_eq_left hk] at ht ⊢
   rw[rat_min_cap hR.scale]
   refine le_min (hX.segment hlr.le hbound) ?_
   calc
    _≤ segment l r (fun _=>rat S (width q)):=by
     apply segment_le hlr.le
     intro j hlj _
     apply L.density_le
     refine⟨rat_nonneg _ _,?_⟩
     intro i hi hji
     have hli:strip n l<L.R i:=
      lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr hlj) (Nat.cast_nonneg n)) hji
     have hiR:=(strip_nonneg n l).trans_lt hli
     obtain⟨U,V,hP,hal,hfixed⟩:=H.layer J hJ hp i hi hiR
     have hc:=hfixed.moving hRate h₁ hw h₂
     exact timedTest.sound hR.count hS hs hδ hδs hb hr ht hP hQ hli hal
      ((rat_le hR.scale).mpr (Nat.le_add_right ..)) hz.le hc
    _=_:=by rw[segment_const,rat,rat,Nat.cast_mul,Nat.cast_sub hlr.le,mul_div_assoc]
 rw[ite_eq_right hk] at ht ⊢
 unfold moveTest at ht
 unfold moveCost
 rcases k with _ | _ | k
 · exact hX.segment hlr.le hbound
 · exact(end_segment hR hm F.good hRate.scale (rat_nonneg _ _) hlr hbound
    (endOK.sound F.good hR.scale ht)).trans (endCost.sound hR.scale hlr.le)
 · exact(affine_segment hR hm F.good hRate.scale (rat_nonneg _ _) hlr hbound
    (affineOK.sound F.good hR.scale ht)).trans (affineCost.sound hR.scale hlr.le)
end JointPlan
def MoveRows.clockCheck(J:MoveRows)(n S M T₀ TE d mode s δ b v denom:ℕ)(C:Rates)
  (R P «X» : ℕ → ℕ) : Bool :=
 J.toRows.check T₀ TE fun i=>
  C.check S (J.w i) (J.a i) (J.T i) &&
  JointPlan.clockCheck n S M T₀ d mode s δ b v denom (J.z (i+1)) (J.a i) (J.T i)
   (J.u i) (J.c i) (J.D i) (J.plan i) R P «X»
theorem MoveRows.clockReady{ι:Type}{I:Finset ι}{weight t N:ι→ℚ}
  {J:MoveRows}{n S M T₀ TE mode s δ b v denom:ℕ}{L:Layers (rat S M)}
  {F : Motion} {Q : ℚ} {C : Rates} {R P «X» : ℕ → ℕ}
  (H:F.Together mode L I weight t N (rat S T₀) (rat S s) (rat S δ) (rat S b) Q)
  (hX : PayTable L n S «X») (hR : Roots n S F.dim R P) (hC : C.Valid F)
  (hS:S=100000000)(hs:0<s)(hδ:0<δ)(hδs:δ≤ s)(hb:0<b)(hr:0<denom)(hQ:rat denom v≤Q)
  (h : J.clockCheck n S M T₀ TE F.dim mode s δ b v denom C R P «X» = true) :
  J.toRows.Ready S T₀ TE I weight t:=by
 apply Rows.ready hR.scale h
 intro j _ hj
 rw[Bool.and_eq_true] at hj
 exact JointPlan.clockCheck.sound H hX hR hS hs hδ hδs hb hr hQ (Rates.check.sound hR.scale hC hj.1) hj.2
end Iris71.Certificate
noncomputable section
namespace Iris71.Certificate.Corridor
open Atlas71 Atlas71.Multi Atlas71.Physical.Revised Koala73.Geometry Finset Module
open Koala6971.Order2 (Source2)
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L)
open Iris71.Geo
open scoped Classical
variable{g F:Decoders}{t:Finset K}{w:K}{r:I→K}{B V:Polynomial K}{a h:ℕ}
local notation "unitC" => Atlas71.Physical.factor
structure Selection(N:Net Ω (Fin 5)) (G C:ℕ) (E:ℚ) {M:ℕ}
  (L:Layers (value M))(f:ℕ)(l:List Bin)(i j:Bin):Prop where
 survey:WindowSurvey N G C E L
 located:Located N C L (Prices f l) l i j
 bounded:Bounded N (value (j.gap+215100)*unitC C) G C
end Iris71.Certificate.Corridor
end
