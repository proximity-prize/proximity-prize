-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart147
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit true
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
section
namespace mdu
noncomputable section
open a6C dHs lEQ lQh Polynomial
open scoped nonZeroDivisors
local notation "PC" => Polynomial.C
local notation "PX" => Polynomial.X
local notation "MP" => MvPolynomial
local notation "MC" => MvPolynomial.C
local notation "MX" => MvPolynomial.X
local notation "qmk" => Ideal.Quotient.mk
private abbrev Param:=MP (Fin 4) FX
private abbrev Den:=nonZeroDivisors Param
private abbrev mdH:Param →+* lE7:=algebraMap _ _
private abbrev Local{R:Type} [CommRing R](p:Param →+* R):=
 Localization (Den.map p)
private abbrev md4{R:Type} [CommRing R](p:Param →+* R):R →+* Local p:=
 algebraMap _ _
private def coeff{R:Type} [CommRing R](p:Param →+* R):
  lE7 →+* Local p:=
 IsLocalization.lift (M:=Den) (g:=(md4 p).comp p)
  fun d=>IsLocalization.map_units (Local p) (M:=Den.map p) ⟨p d,⟨d,d.prop,rfl⟩⟩
@[simp] private theorem mdD {R:Type} [CommRing R] (p:Param →+* R) (x:Param):
  coeff p (mdH x)=md4 p (p x):=IsLocalization.lift_eq _ x
private def descend{R T:Type} [CommRing R][CommRing T]
  (p:Param →+* R)(r:R →+* T)(k:lE7 →+* T)
  (h:r.comp p=k.comp mdH):Local p →+* T:=
 IsLocalization.lift (M:=Den.map p) (g:=r) <| by
  rintro ⟨_,x,hx,rfl⟩
  change IsUnit (r (p x))
  rw[show r (p x)=k (mdH x) from RingHom.congr_fun h x]
  exact(IsLocalization.map_units lE7 (M:=Den) ⟨x,hx⟩).map k
@[simp] private theorem mdG {R T:Type} [CommRing R] [CommRing T]
  {p:Param →+* R}{r:R →+* T}{k:lE7 →+* T}
  (h:r.comp p=k.comp mdH)(x:R):
  descend p r k h (md4 p x)=r x:=IsLocalization.lift_eq _ x
private theorem mdF{R T:Type} [CommRing R][CommRing T]
  {p:Param →+* R}{r:R →+* T}{k:lE7 →+* T}
  (h:r.comp p=k.comp mdH):
  (descend p r k h).comp (coeff p)=k:=by
 apply IsLocalization.ringHom_ext Den
 apply RingHom.ext
 intro x
 simpa only[RingHom.comp_apply,mdD,mdG] using RingHom.congr_fun h x
private theorem mdV{R T:Type} [CommRing R][CommRing T]
  (p:Param →+* R)(f:R →+* T):
  IsLocalization ((Den.map p).map f) (Local (f.comp p)):=by
 change IsLocalization ((Den.map p.toMonoidHom).map f.toMonoidHom) _
 rw[Submonoid.map_map]
 exact inferInstanceAs (IsLocalization (Den.map (f.comp p)) (Local (f.comp p)))
private def localMap{R T:Type} [CommRing R][CommRing T]
  (p:Param →+* R)(f:R →+* T):Local p →+* Local (f.comp p):=
 letI:=mdV p f
 IsLocalization.map _ f (Den.map p).le_comap_map
@[simp] private theorem mdW {R T:Type} [CommRing R] [CommRing T]
  (p:Param →+* R)(f:R →+* T)(x:R):
  localMap p f (md4 p x)=md4 (f.comp p) (f x):=by
 let:=mdV p f
 unfold localMap
 apply IsLocalization.map_eq
private theorem mdU{R T:Type} [CommRing R][CommRing T]
  (p:Param →+* R)(f:R →+* T)(hf:Function.Injective f):
  Function.Injective (localMap p f):=by
 let:=mdV p f
 unfold localMap
 apply IsLocalization.map_injective_of_injective
 exact hf
private theorem mdT{R T:Type} [CommRing R][CommRing T]
  (p:Param →+* R)(f:R →+* T):
  (localMap p f).comp (coeff p)=coeff (f.comp p):=by
 apply IsLocalization.ringHom_ext Den
 apply RingHom.ext
 intro x
 simp only[RingHom.comp_apply,mdD,mdW]
private def slope{R:Type} [Zero R](b:Bool)(s:R):R:=if b then s else 0
@[simp] private theorem map_slope {R T:Type} [CommRing R] [CommRing T]
  (f:R →+* T)(b:Bool)(s:R):f (slope b s)=slope b (f s):=by
 cases b<;>simp[slope]
private def parameters{R:Type} [CommRing R](c:FX →+* R)(b:Bool)
  (a s u y v:R):Param →+* R:=
 MvPolynomial.eval₂Hom c ![a,s,u,y+slope b s*v]
private theorem mdE{R T:Type} [CommRing R][CommRing T]
  (f:R →+* T)(c:FX →+* R)(b:Bool)(a s u y v:R):
  f.comp (parameters c b a s u y v) =
   parameters (f.comp c) b (f a) (f s) (f u) (f y) (f v):=by
 apply MvPolynomial.ringHom_ext
 · intro x
   simp[parameters]
 · intro i
   fin_cases i<;>simp[parameters]
private theorem lTw(f:(Polynomial FX)):lFD (PC f)=lFW f:=by
 have h:(dLk.comp toRoot).comp (Polynomial.mapRingHom MC)=lFW:=by
  apply Polynomial.ringHom_ext
  · intro a
    simp[lFW,dLk,toRoot,dLl]
  · simp[lFW,dLk,toRoot]
 simpa[lFD,toJet,lFw,lER.lFv] using RingHom.congr_fun h f
@[simp] private theorem mdR:lFD ((PC (PX:(Polynomial FX))):ODE)=MX 2:=by
 simp[lTw,lFW]
@[simp] private theorem mdQ:lFD (PX:ODE)=MX 3:=by
 change ((PX:ODE).map (Polynomial.mapRingHom MC)).eval₂
  (dLk.comp toRoot) (MX 3)=_
 rw[Polynomial.map_X,Polynomial.eval₂_X]
@[simp] private theorem mdS (c:FX):lFD (PC (PC c):ODE)=MC c:=by
 simp[lTw,lFW]
private abbrev Source(I:Ideal dJB):=MP (Fin 3) (lP7 I)
private abbrev Parent(I:Ideal dJB):=MP (Fin 2) (CoordinateRing I)
private abbrev mef(I:Ideal dJB):ODE →+* Source I:=
 MvPolynomial.C.comp (qmk (I.comap lFD))
private abbrev md6(I:Ideal dJB):dJB →+* Parent I:=
 MvPolynomial.C.comp (qmk I)
@[simp] private theorem mee (I:Ideal dJB) (z:ODE):
  lWt I (mef I z)=md6 I (lFD z):=by
 change lWt I (MC (qmk (I.comap lFD) z))=_
 simp only[lWt,MvPolynomial.eval₂Hom_C,RingHom.comp_apply,Ideal.quotientMap_mk]
private def meg(I:Ideal dJB)(b:Bool):Param →+* Source I:=
 parameters ((mef I).comp (Polynomial.C.comp PC)) b (MX 0) (MX 1) (MX 2)
  (mef I (PC PX)) (mef I PX)
private abbrev md7(I:Ideal dJB)(b:Bool):Param →+* Parent I:=
 (lWt I).comp (meg I b)
private theorem md8(I:Ideal dJB)(b:Bool):
  md7 I b=parameters ((md6 I).comp MC) b (MX 0) (MX 1)
   (md6 I (MX 0)+MX 0*md6 I (MX 1))
   (md6 I (MX 2)) (md6 I (MX 3)):=by
 unfold md7 meg
 rw[mdE]
 have hc:(lWt I).comp ((mef I).comp (Polynomial.C.comp PC)) =
   (md6 I).comp MC:=by
  apply RingHom.ext
  intro x
  exact(mee I (PC (PC x))).trans
   (congrArg (md6 I) (mdS x))
 rw[hc]
 simp[lWt,md6]
private theorem mdI(x:FX):mdH (MC x)=algebraMap FX lE7 x:=
 (IsScalarTower.algebraMap_apply FX Param lE7 x).symm
private def lTk(b:Bool):ODE →+* (Polynomial lE7):=
 eval₂RingHom (eval₂RingHom (Polynomial.C.comp (algebraMap FX lE7))
  (PC (lGe 3)-PC (slope b (lGe 1))*PX)) PX
private theorem mdO(G:ODE):lTk false G=lUF G:=by
 have h:lTk false=Polynomial.mapRingHom
   (eval₂RingHom (algebraMap FX lE7) (lGe 3)):=by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext
    · intro x
      simp[lTk]
    · simp[lTk,slope]
  · simp[lTk]
 exact RingHom.congr_fun h G
private abbrev mdt(G:ODE)(b:Bool):Ideal (Polynomial lE7):=
 Ideal.span {lTk b G}
private def mdK(I:Ideal dJB)(G:ODE)(b:Bool)
  (hi:I.comap lFD=Ideal.span {G}):
  Source I →+* (Polynomial lE7) ⧸ mdt G b:=
 MvPolynomial.eval₂Hom (Ideal.quotientMap (mdt G b) (lTk b) (by
  rw[hi,Ideal.span_le]
  intro z hz
  obtain rfl:=Set.mem_singleton_iff.mp hz
  exact Ideal.subset_span rfl))
  ![algebraMap _ _ (lGe 0),algebraMap _ _ (lGe 1),
   algebraMap _ _ (lGe 2)]
private theorem mdL(I:Ideal dJB)(G:ODE)(b:Bool)
  (hi:I.comap lFD=Ideal.span {G}):
  (mdK I G b hi).comp (meg I b) =
   (algebraMap lE7 ((Polynomial lE7) ⧸ mdt G b)).comp mdH:=by
 apply MvPolynomial.ringHom_ext
 · intro x
   simp[meg,parameters,mdK,mef,Ideal.quotientMap_mk,lTk,mdI]
   rfl
 · intro i
   fin_cases i
   · simp[meg,parameters,mdK,lGe]
   · simp[meg,parameters,mdK,lGe]
   · simp[meg,parameters,mdK,lGe]
   · cases b <;>
      simp[meg,parameters,mef,mdK,Ideal.quotientMap_mk,lTk,
       slope,lGe]<;>first | rfl | exact sub_add_cancel _ _
private theorem mdN(I:Ideal dJB)(G:ODE)(b:Bool)
  (hi:I.comap lFD=Ideal.span {G}):
  ∃f:((Polynomial lE7) ⧸ mdt G b) →+* Local (meg I b),
   Function.Injective f ∧
   f.comp (algebraMap lE7 ((Polynomial lE7) ⧸ mdt G b)) =
    coeff (meg I b):=by
 let p:=meg I b
 let w:(Polynomial lE7) →+* Local p:=
  eval₂RingHom (coeff p) (md4 p (mef I PX))
 have hw:w.comp (lTk b)=(md4 p).comp (mef I):=by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext
    · intro x
      simp[w,p,lTk, ←mdI,meg,parameters]
    · cases b<;>simp[w,p,lTk,lGe,meg,parameters,slope]
  · simp[w,lTk]
 have hzero:w (lTk b G)=0:=by
  change (w.comp (lTk b)) G=0
  rw[hw]
  have hg:G∈I.comap lFD:=by rw[hi];exact Ideal.subset_span rfl
  change md4 p (MC (qmk (I.comap lFD) G))=0
  rw[Ideal.Quotient.eq_zero_iff_mem.mpr hg,map_zero,map_zero]
 have hker:mdt G b≤RingHom.ker w:=
  Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr hzero))
 let f:=Ideal.Quotient.lift (mdt G b) w (fun z hz=>RingHom.mem_ker.mp (hker hz))
 have hf:f.comp (algebraMap lE7 ((Polynomial lE7) ⧸ mdt G b)) =
   coeff p:=by
  apply RingHom.ext
  intro x
  change f (qmk (mdt G b) (PC x))=coeff p x
  simp[f,w]
 let r:=descend p (mdK I G b hi) _ (mdL I G b hi)
 have hr:=mdF (mdL I G b hi)
 have hid:r.comp f=RingHom.id _:=by
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext
  · intro x
    change (r.comp (f.comp (algebraMap lE7 ((Polynomial lE7) ⧸ mdt G b)))) x=_
    rw[hf]
    exact RingHom.congr_fun hr x
  · change r (f (qmk (mdt G b) PX))=qmk (mdt G b) PX
    simp[f,w,r,mdK,mef,Ideal.quotientMap_mk,lTk]
 have hinv:Function.LeftInverse r f:=fun x=>RingHom.congr_fun hid x
 exact⟨f,hinv.injective,hf⟩
private def mdP(b:Bool):lE6:=
 MX 2+MC (slope b (lGe 1))*MX 3-MC (lGe 3)
private abbrev mdx(I:Ideal dJB)(b:Bool):Ideal lE6:=
 I.map lF1⊔Ideal.span {lF4,mdP b}
private abbrev Target(I:Ideal dJB)(b:Bool):=lE6 ⧸ mdx I b
private abbrev mel(I:Ideal dJB)(b:Bool):lE7 →+* Target I b:=
 algebraMap _ _
private def meh(I:Ideal dJB)(b:Bool):Parent I →+* Target I b:=
 MvPolynomial.eval₂Hom
  (Ideal.quotientMap (mdx I b) lF1 (Ideal.le_comap_map.trans
   (Ideal.comap_mono le_sup_left)))
  ![mel I b (lGe 0),mel I b (lGe 1)]
@[simp] private theorem mej (I:Ideal dJB) (b:Bool) (x:dJB):
  meh I b (MC (qmk I x))=qmk (mdx I b) (lF1 x):=by
 simp[meh,Ideal.quotientMap_mk]
@[simp] private theorem mei (I:Ideal dJB) (b:Bool) (i:Fin 2):
  meh I b (MX i) =
   ![mel I b (lGe 0),mel I b (lGe 1)] i:=
 MvPolynomial.eval₂Hom_X' _ _ _
private theorem mek(I:Ideal dJB)(b:Bool):
  (meh I b).comp (md7 I b)=(mel I b).comp mdH:=by
 apply MvPolynomial.ringHom_ext
 · intro x
   simp only[RingHom.comp_apply,md8,parameters,MvPolynomial.eval₂Hom_C,
    mej,lF1,MvPolynomial.map_C,mdI]
   rfl
 · intro i
   fin_cases i
   · simp[md8,parameters,lGe]
   · simp[md8,parameters,lGe]
   · simp[md8,parameters,lF1]
     apply sub_eq_zero.mp
     change (qmk (mdx I b) (MX 0)+qmk (mdx I b) (MC (lGe 0)) *
      qmk (mdx I b) (MX 1))-qmk (mdx I b) (MC (lGe 2))=0
     rw[←map_mul, ←map_add, ←map_sub]
     exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right (Ideal.subset_span
      (show lF4∈{lF4,mdP b} by simp)))
   · simp[md8,parameters,lF1]
     rw[←map_slope (mel I b)]
     apply sub_eq_zero.mp
     change (qmk (mdx I b) (MX 2) +
      qmk (mdx I b) (MC (slope b (lGe 1))) *
      qmk (mdx I b) (MX 3))-qmk (mdx I b) (MC (lGe 3))=0
     rw[←map_mul, ←map_add, ←map_sub]
     exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right (Ideal.subset_span
      (show mdP b∈{lF4,mdP b} by simp)))
private theorem mdY{R T:Type} [CommRing R][CommRing T]
  (f:R →+* T)(x a y:R):f x+f a*f y-f (x+a*y)=0:=by
 simp
private theorem md9{T:Type} [CommRing T](I:Ideal dJB)(b:Bool)
  (n:Parent I →+* T)(k:lE7 →+* T)(hk:k.comp mdH=n.comp (md7 I b)):
  ∃r:Target I b →+* T,r.comp (meh I b)=n:=by
 let w:lE6 →+* T:=MvPolynomial.eval₂Hom k (fun i=>n (md6 I (MX i)))
 have hw:w.comp lF1=n.comp (md6 I):=by
  apply MvPolynomial.ringHom_ext
  · intro x
    simp only[RingHom.comp_apply,lF1,MvPolynomial.map_C,w,MvPolynomial.eval₂Hom_C,
     ←mdI]
    simpa only[RingHom.comp_apply,md8,parameters,MvPolynomial.eval₂Hom_C]
     using RingHom.congr_fun hk (MC x)
  · intro i
    simp[w,lF1]
 have hcoeff (i:Fin 4):k (lGe i)=n
   (![MX 0,MX 1,md6 I (MX 0)+MX 0*md6 I (MX 1),
    md6 I (MX 2)+slope b (MX 1)*md6 I (MX 3)] i):=by
  change k (mdH (MX i))=_
  simpa only[RingHom.comp_apply,md8,parameters,MvPolynomial.eval₂Hom_X']
   using RingHom.congr_fun hk (MX i)
 have hwC (x:lE7):w (MC x)=k x:=MvPolynomial.eval₂Hom_C _ _ _
 have hwX (i:Fin 4):w (MX i)=n (md6 I (MX i)):=MvPolynomial.eval₂Hom_X' _ _ _
 have hw_seed:w lF4=0:=by
  simp only[lF4,w.map_sub,w.map_add,w.map_mul,hwX,hwC]
  rw[hcoeff 0,hcoeff 2]
  simp only[Matrix.cons_val_zero,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  exact mdY n (md6 I (MX 0)) (MX 0) (md6 I (MX 1))
 have hw_jet:w (mdP b)=0:=by
  simp only[mdP,w.map_sub,w.map_add,w.map_mul,hwX,hwC,map_slope k]
  rw[hcoeff 1,hcoeff 3]
  simp only[Matrix.cons_val_one,Matrix.cons_val_zero,Matrix.cons_val_three,
   Matrix.head_cons,Matrix.tail_cons, ←map_slope n]
  exact mdY n (md6 I (MX 2)) (slope b (MX 1)) (md6 I (MX 3))
 have hker:mdx I b≤RingHom.ker w:=by
  apply sup_le
  · rw[Ideal.map_le_iff_le_comap,RingHom.comap_ker,hw]
    intro x hx
    apply RingHom.mem_ker.mpr
    change n (MC (qmk I x))=0
    rw[Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero,map_zero]
  · rw[Ideal.span_le]
    intro z hz
    simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact RingHom.mem_ker.mpr hw_seed
    · exact RingHom.mem_ker.mpr hw_jet
 let r:=Ideal.Quotient.lift (mdx I b) w (fun z hz=>RingHom.mem_ker.mp (hker hz))
 have hrC (x:lE7):r (mel I b x)=k x:=by
  change r (qmk (mdx I b) (MC x))=_
  rw[Ideal.Quotient.lift_mk,hwC]
 refine⟨r, ?_⟩
 apply MvPolynomial.ringHom_ext
 · intro z
   obtain⟨x,rfl⟩:=Ideal.Quotient.mk_surjective z
   change r (meh I b (MC (qmk I x)))=n (md6 I x)
   rw[mej]
   exact RingHom.congr_fun hw x
 · intro i
   rw[RingHom.comp_apply,mei]
   fin_cases i
   · exact(hrC (lGe 0)).trans (hcoeff 0)
   · exact(hrC (lGe 1)).trans (hcoeff 1)
private theorem mdX(I:Ideal dJB)(b:Bool):
  ∃f:Local (md7 I b) →+* Target I b,
   Function.Injective f∧f.comp (coeff (md7 I b))=mel I b:=by
 let p:=md7 I b
 let f:=descend p (meh I b) (mel I b) (mek I b)
 obtain⟨r,hr⟩:=md9 I b (md4 p) (coeff p)
  (RingHom.ext (mdD p))
 have hid:r.comp f=RingHom.id _:=by
  apply IsLocalization.ringHom_ext (Den.map p)
  apply RingHom.ext
  intro x
  change r (f (md4 p x))=md4 p x
  rw[show f (md4 p x)=meh I b x from mdG _ _]
  exact RingHom.congr_fun hr x
 have hinv:Function.LeftInverse r f:=fun x=>RingHom.congr_fun hid x
 exact⟨f,hinv.injective,mdF _⟩
private theorem med(I:Ideal dJB)(G:ODE)(b:Bool)
  (hi:I.comap lFD=Ideal.span {G})(hinj:Function.Injective (lWt I)):
  ∃f:((Polynomial lE7) ⧸ mdt G b) →ₗ[lE7] Target I b,
   Function.Injective f:=by
 obtain⟨f,hf,hfC⟩:=mdN I G b hi
 obtain⟨g,hg,hgC⟩:=mdX I b
 let m:=localMap (meg I b) (lWt I)
 have hm:=mdU (meg I b) (lWt I) hinj
 let e:((Polynomial lE7) ⧸ mdt G b) →ₐ[lE7] Target I b:=
  { g.comp (m.comp f) with
    commutes':=fun x=>by
     change (g.comp (m.comp (f.comp (algebraMap lE7 _)))) x=_
     rw[hfC,mdT,hgC] }
 exact⟨e.toLinearMap,hg.comp (hm.comp hf)⟩
theorem proof:lQh.c2:=by
 intro I G hi hinj
 constructor
 · let injects (J:Ideal (Polynomial lE7)) (L:Ideal lE6):Prop:=
    ∃f:((Polynomial lE7) ⧸ J) →ₗ[lE7] (lE6 ⧸ L),Function.Injective f
   have h:injects (mdt G false) (mdx I false):=
    med I G false hi hinj
   have hsource:mdt G false=Ideal.span {lUF G}:=
    congrArg (fun z:(Polynomial lE7)=>Ideal.span {z}) (mdO G)
   have hline:mdP false=MX 2-MC (lGe 3):=by simp[mdP,slope]
   have htarget:mdx I false =
     I.map lF1⊔Ideal.span {lF4,MX 2-MC (lGe 3)}:=
    congrArg (fun z=>I.map lF1⊔Ideal.span {lF4,z}) hline
   rw[hsource,htarget] at h
   exact h
 · exact med I G true hi hinj
end
end mdu
end
section
namespace mdw
noncomputable section
open K1 a6C lER lES Polynomial UniqueFactorizationMonoid
open scoped BigOperators
abbrev mc8:Seeds →+* Jet:=C.comp C
theorem md5{D:Jet}(hi:Irreducible D)(hv:D.natDegree=0)
  (hs:D∉Set.range mc8):
  C (D.coeff 0)=D∧Irreducible (D.coeff 0)∧0<(D.coeff 0).natDegree:=by
 have hC:=(eq_C_of_natDegree_eq_zero hv).symm
 have hiC:Irreducible (C (D.coeff 0):Jet):=by rwa[hC]
 refine⟨hC,⟨fun h=>hiC.not_isUnit (h.map C), ?_⟩, ?_⟩
 · intro a b hab
   have he:(C (D.coeff 0):Jet)=C a*C b:=by rw[←C_mul,hab]
   exact(hiC.isUnit_or_isUnit he).imp isUnit_C.mp isUnit_C.mp
 · by_contra! h
   exact hs ⟨(D.coeff 0).coeff 0,by
    change C (C ((D.coeff 0).coeff 0))=D
    rw[←eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h),hC]⟩
theorem mdZ(z:K)(S:(Polynomial K))(f:Equation):
  dKQ z S (C f)=lFe f z S:=by
 change (C f:Jet).eval₂ _ _=_
 rw[eval₂_C]
 rfl
theorem md1(z:K)(S:(Polynomial K))(a:Seeds):
  dKQ z S (mc8 a)=lFz z a:=by
 change dKQ z S (C (C a))=_
 rw[mdZ,lFe,eval₂_C]
theorem md0(z:K)(S:(Polynomial K))(g:lEN):
  dKQ z S (lFv g)=lFu g S:=by
 have hgraph:(lFz z).comp MvPolynomial.C=RingHom.id FX:=by
  ext1 a
  exact MvPolynomial.eval_C _
 have hcoeff:(eval₂RingHom (lFz z) (atX S)).comp
   (Polynomial.mapRingHom MvPolynomial.C)=evalRingHom (atX S):=by
  apply RingHom.ext
  intro f
  change (f.map MvPolynomial.C).eval₂ (lFz z) (atX S)=f.eval (atX S)
  rw[eval₂_map,hgraph,eval₂_id]
 change (g.map (Polynomial.mapRingHom MvPolynomial.C)).eval₂
  (eval₂RingHom (lFz z) (atX S)) (atX S.derivative)=g.eval₂ _ _
 rw[eval₂_map,hcoeff]
end
end mdw
end
end
section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace mdv
noncomputable section
open lQv lYj IsDedekindDomain
open scoped WithZero IntermediateField.algebraAdjoinAdjoin
variable{F K:Type} [Field F][Field K][Algebra F K]
private theorem adjoin_inv(x:K):
  IntermediateField.adjoin F ({x⁻¹}:Set K)=IntermediateField.adjoin F {x}:=by
 apply le_antisymm<;>apply IntermediateField.adjoin_le_iff.mpr
 · exact Set.singleton_subset_iff.mpr
    (IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self F x))
 · apply Set.singleton_subset_iff.mpr
   change x∈IntermediateField.adjoin F ({x⁻¹}:Set K)
   simpa only[inv_inv] using
    (IntermediateField.adjoin F ({x⁻¹}:Set K)).inv_mem
     (IntermediateField.mem_adjoin_simple_self F x⁻¹)
private theorem mea{x:K}(w:Place F K)(h:w.val x≤1):
  lVn w x=0:=by
 by_cases hx:w.val x=0
 · simp[lVn,hx]
 have hlog:=(WithZero.log_le_log hx one_ne_zero).mpr h
 rw[WithZero.log_one] at hlog
 unfold lVn
 omega
private theorem men{v w:Valuation K ℤᵐ⁰}
  (hv:Function.Surjective v)(hw:Function.Surjective w)(h:v.IsEquiv w):
  v=w:=by
  open WithZero in
 have hsmall {z:ℤᵐ⁰} (hz:z<1):z≤exp (-1:ℤ):=by
  apply(lt_mul_exp_iff_le (y:=exp (-1:ℤ)) exp_ne_zero).mp
  simpa only[←exp_add,neg_add_cancel,exp_zero] using hz
 obtain⟨π,hπ⟩:=hv (WithZero.exp (-1:ℤ))
 obtain⟨τ,hτ⟩:=hw (WithZero.exp (-1:ℤ))
 have hπw:w π=WithZero.exp (-1:ℤ):=by
  apply le_antisymm
  · apply hsmall
    apply h.lt_one_iff_lt_one.mp
    simp[hπ]
  · rw[←hτ, ←h.le_iff_le,hπ]
    apply hsmall
    apply h.lt_one_iff_lt_one.mpr
    simp[hτ]
 ext a
 by_cases ha:a=0
 · simp[ha]
 · have hpow (u:Valuation K ℤᵐ⁰) (hu:u π=WithZero.exp (-1:ℤ)):
     u (π^(-WithZero.log (v a)))=v a:=by
    rw[map_zpow₀,hu, ←WithZero.exp_zsmul]
    have hs:(-WithZero.log (v a))•(-1:ℤ)=WithZero.log (v a):=by simp
    rw[hs,WithZero.exp_log (v.ne_zero_iff.mpr ha)]
   exact(hpow w hπw).symm.trans (h.eq_iff.mp (hpow v hπ))
section Chart
variable{t:K}
local notation "A" => dJX F K t
local notation "B" => Normalization F K t
local notation "p" => origin F K t
private abbrev parameter:A:=⟨t,Algebra.self_mem_adjoin_singleton F t⟩
private def lYF(ht:Transcendental F t):(A ⧸ p) ≃ₐ[F] F:=by
 let e:=Polynomial.algEquivOfTranscendental F t ht
 refine(Ideal.quotientEquivAlg (Ideal.span {Polynomial.X}) p e ?_).symm.trans ?_
 · rw[Ideal.map_span,Set.image_singleton]
   unfold origin
   change Ideal.span {parameter}=Ideal.span {e Polynomial.X}
   simp only[e,parameter,Polynomial.algEquivOfTranscendental_apply_X]
 · rw[show(Ideal.span {Polynomial.X}:Ideal (Polynomial F)) =
     Ideal.span {Polynomial.X-Polynomial.C (0:F)} by rw[map_zero,sub_zero]]
   exact Polynomial.quotientSpanXSubCAlgEquiv (0:F)
private theorem mdC(w:Place F K)(hw:w.val t<1)(a:A):
  w.val (algebraMap A K a)≤1:=by
 obtain⟨a,ha⟩:=a
 change w.val a≤1
 induction ha using Algebra.adjoin_induction with
 | mem y hy=>
  obtain rfl:=Set.mem_singleton_iff.mp hy
  exact hw.le
 | algebraMap c=>
  by_cases hc:c=0
  · simp[hc]
  · exact(w.trivial c hc).le
 | add a b ha hb hwa hwb=>
  exact(w.val.map_add _ _).trans (max_le hwa hwb)
 | mul a b ha hb hwa hwb=>
  rw[map_mul]
  exact mul_le_one' hwa hwb
private theorem md3(w:Place F K)(hw:w.val t<1)(b:B):
  w.val (algebraMap B K b)≤1:=by
 let O:=w.val.valuationSubring
 let f:A →+* O:=(algebraMap A K).codRestrict O.toSubring (mdC w hw)
 let:Algebra A O:=f.toAlgebra
 let:IsScalarTower A O K:=IsScalarTower.of_algebraMap_eq (fun _=>rfl)
 have hb:IsIntegral O (b.val:K):=IsIntegral.tower_top b.property
 exact(Valuation.valuationSubring.integers w.val).isIntegral_iff_v_le_one.mp hb
private def dUb(w:Place F K)(hw:w.val t<1):B →ₐ[F] w.val.valuationSubring:=
 { (algebraMap B K).codRestrict w.val.valuationSubring.toSubring
    (md3 w hw) with
   commutes':=fun c=>Subtype.ext ((IsScalarTower.algebraMap_apply F B K c).symm) }
private def meb(w:Place F K)(hw:w.val t<1):
  B →ₐ[F] IsLocalRing.ResidueField w.val.valuationSubring:=
 (IsScalarTower.toAlgHom F w.val.valuationSubring _).comp (dUb w hw)
private def mdy(w:Place F K)(hw:w.val t<1):Ideal B:=
 RingHom.ker (meb w hw)
private theorem md2(w:Place F K)(hw:w.val t<1)(b:B):
  b∈mdy w hw↔w.val (algebraMap B K b)<1:=by
 change IsLocalRing.residue _ (dUb w hw b)=0↔_
 rw[IsLocalRing.residue_eq_zero_iff]
 exact w.val.mem_maximalIdeal_iff
private def center(ht:Transcendental F t)(w:Place F K)(hw:w.val t<1):
  Ideal.primesOver p B:=by
 let P:=mdy w hw
 have:P.IsPrime:=RingHom.ker_isPrime (meb w hw).toRingHom
 refine⟨P,inferInstance,⟨(lYG ht).eq_of_le
  (Ideal.IsPrime.ne_top inferInstance) ?_⟩⟩
 change Ideal.span {parameter}≤P.under A
 apply(Ideal.span_singleton_le_iff_mem _).mpr
 change algebraMap A B parameter∈mdy w hw
 exact(md2 w hw _).mpr hw
private theorem mdM(ht:Transcendental F t):
  algebraMap A B parameter≠0:=by
 intro h
 exact ht.ne_zero (congrArg Subtype.val h)
private def mdJ(ht:Transcendental F t)(P:Ideal.primesOver p B):
  HeightOneSpectrum B:=by
 have:P.val.LiesOver p:=P.property.2
 refine⟨P.val,P.property.1, ?_⟩
 intro h
 have hmem:algebraMap A B parameter∈P.val:=
  (P.val.mem_of_liesOver p _).mp (Ideal.mem_span_singleton_self _)
 rw[h,Ideal.mem_bot] at hmem
 exact mdM ht hmem
variable[IsDedekindDomain (Normalization F K t)][IsFractionRing (Normalization F K t) K]
private theorem lZj(ht:Transcendental F t)(w:Place F K)(hw:w.val t<1):
  (mdJ ht (center ht w hw)).valuation K=w.val:=by
 let v:=mdJ ht (center ht w hw)
 have hbelow:v.valuationSubringAtPrime K≤w.val.valuationSubring:=by
  intro y hy
  rw[v.valuationSubringAtPrime_eq_valuationSubring] at hy
  obtain⟨a,s,hs⟩:=v.exists_primeCompl_mul_eq_of_integer y hy
  have hsV:w.val (algebraMap B K s)=1:=
   le_antisymm (md3 w hw s)
    (le_of_not_gt fun h=>s.property ((md2 w hw s).mpr h))
  change w.val y≤1
  have hval:=congrArg (fun b:K=>w.val b) hs
  rw[map_mul,hsV,mul_one] at hval
  exact hval.trans_le (md3 w hw a)
 have hproper:w.val.valuationSubring≠ ⊤ := by
  rw[ne_eq,Valuation.valuationSubring_eq_top_iff,not_not]
  exact(Valuation.isNontrivial_iff_exists_lt_one w.val).mpr ⟨t,ht.ne_zero,hw⟩
 have hring:=(v.valuationSubringAtPrime_eq_valuationSubring (K:=K)).symm.trans
  (ValuationSubring.eq_of_le_of_ne_top _ hbelow hproper)
 exact men (v.valuation_surjective K) w.surj
  ((Valuation.isEquiv_iff_valuationSubring (v.valuation K) w.val).mpr hring)
private theorem mdz(ht:Transcendental F t):
  Function.Injective (fun w:{w:Place F K // w.val t<1}=>center ht w.1 w.2):=by
 rintro ⟨w,hw⟩ ⟨v,hv⟩ h
 apply Subtype.ext
 have he:=congrArg (fun P:Ideal.primesOver p B=>(mdJ ht P).valuation K) h
 rw[lZj ht w hw,lZj ht v hv] at he
 cases w
 cases v
 cases he
 rfl
private theorem mdA(ht:Transcendental F t)(w:Place F K)(hw:w.val t<1):
  (-WithZero.log (w.val t)).toNat=(center ht w hw).val.ramificationIdx A:=by
 let P:=center ht w hw
 have:P.val.IsPrime:=P.property.1
 have:P.val.LiesOver p:=P.property.2
 let v:=mdJ ht P
 let b:B:=algebraMap A B parameter
 have hb:b≠0:=mdM ht
 have hspan:Ideal.map (algebraMap A B) p=Ideal.span {b}:=by
  simp only[origin,Ideal.map_span,Set.image_singleton,b,parameter]
 have hmap:Ideal.map (algebraMap A B) p≠ ⊥ := by
  rw[hspan,ne_eq,Ideal.span_singleton_eq_bot]
  exact hb
 change (-WithZero.log (w.val t)).toNat=P.val.ramificationIdx A
 rw[Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity p P.val hmap,hspan]
 rw[←lZj ht w hw]
 change (-WithZero.log (v.valuation K (algebraMap B K b))).toNat =
  multiplicity v.asIdeal (Ideal.span {b})
 simp only[v.valuation_of_algebraMap,v.intValuation_eq_exp_neg_multiplicity hb,
  WithZero.log_exp,neg_neg,Int.toNat_natCast]
private theorem mec(ht:Transcendental F t)
  (w:Place F K)(hw:w.val t<1):Function.Surjective (meb w hw):=by
 let P:=center ht w hw
 have:P.val.LiesOver p:=P.property.2
 have:Ideal.IsMaximal p:=lYG ht
 have:P.val.IsMaximal:=Ideal.IsMaximal.of_liesOver_isMaximal P.val p
 let v:=mdJ ht P
 let f:=meb w hw
 let e:(B ⧸ P.val) →ₐ[F] IsLocalRing.ResidueField w.val.valuationSubring:=
  Ideal.kerLiftAlg f
 let:Field (B ⧸ P.val):=Ideal.Quotient.field P.val
 intro y
 obtain⟨a,rfl⟩:=IsLocalRing.residue_surjective (R:=w.val.valuationSubring) y
 have ha:v.valuation K (a:K)≤1:=by
  rw[lZj ht w hw]
  exact a.property
 obtain⟨b,d,hbd⟩:=v.exists_primeCompl_mul_eq_of_integer (a:K) ha
 have hd:Ideal.Quotient.mk P.val (d:B)≠0:=
  fun h=>d.property (Ideal.Quotient.eq_zero_iff_mem.mp h)
 obtain⟨z,hz⟩:=Ideal.Quotient.mk_surjective ((Ideal.Quotient.mk P.val (d:B))⁻¹)
 have hdz:f (d:B)*f z=1:=by
  change e (Ideal.Quotient.mk P.val (d:B))*e (Ideal.Quotient.mk P.val z)=1
  rw[←map_mul,hz,mul_inv_cancel₀ hd,map_one]
 have hmul:a*dUb w hw d=dUb w hw b:=Subtype.ext hbd
 have hres:=congrArg (IsLocalRing.residue w.val.valuationSubring) hmul
 rw[map_mul] at hres
 change IsLocalRing.residue _ a*f d=f b at hres
 refine⟨b*z, ?_⟩
 change f (b*z)=_
 rw[map_mul, ←hres,mul_assoc,hdz,mul_one]
private theorem mdB(ht:Transcendental F t)
  (w:Place F K)(hw:w.val t<1):
  residueDegree w=(center ht w hw).val.inertiaDeg A:=by
 let P:=center ht w hw
 have:P.val.LiesOver p:=P.property.2
 have:Ideal.IsMaximal p:=lYG ht
 have:P.val.IsMaximal:=Ideal.IsMaximal.of_liesOver_isMaximal P.val p
 let e:(B ⧸ P.val) ≃ₐ[F] IsLocalRing.ResidueField w.val.valuationSubring:=
  Ideal.quotientKerAlgEquivOfSurjective (mec ht w hw)
 change Module.finrank F (IsLocalRing.ResidueField w.val.valuationSubring)=P.val.inertiaDeg A
 rw[←e.toLinearEquiv.finrank_eq,Ideal.inertiaDeg_eq_of_isMaximal p P.val]
 let e₀:=(lYF ht).symm
 apply Algebra.finrank_eq_of_equiv_equiv e₀.toRingEquiv (RingEquiv.refl (B ⧸ P.val))
 apply RingHom.ext
 intro c
 change algebraMap (A ⧸ p) (B ⧸ P.val) (e₀ c)=algebraMap F (B ⧸ P.val) c
 have he₀:e₀ c=algebraMap F (A ⧸ p) c:=by
  simpa only[Algebra.algebraMap_self_apply] using e₀.commutes c
 rw[he₀, ←IsScalarTower.algebraMap_apply F (A ⧸ p) (B ⧸ P.val)]
end Chart
theorem proof:lQv.c8:=by
 classical
 intro F K _ _ _ x S hx
 let t:=x⁻¹
 have ht:Transcendental F t:=fun hi=>hx.1 (IsAlgebraic.inv_iff.mp hi)
 let A:=dJX F K t
 let B:=Normalization F K t
 let L:=IntermediateField.adjoin F ({t}:Set K)
 let p:=origin F K t
 have hL:L=IntermediateField.adjoin F ({x}:Set K):=adjoin_inv x
 have:Module.Finite L K:=hL.symm ▸ hx.2.1
 have:Algebra.IsSeparable L K:=hL.symm ▸ hx.2.2
 have:IsPrincipalIdealRing A:=lYI ht
 have:Module.IsTorsionFree A K:= .trans_faithfulSMul A L K
 have:Module.Free A B:=IsIntegralClosure.module_free A L K B
 have:Module.Finite A B:=IsIntegralClosure.finite A L K B
 have:IsDedekindDomain B:=IsIntegralClosure.isDedekindDomain A L K B
 have:IsFractionRing B K:=integralClosure.isFractionRing_of_finite_extension L K
 have:Ideal.IsMaximal p:=lYG ht
 have:p.IsPrime:=Ideal.IsMaximal.isPrime inferInstance
 let T:=S.subtype (fun w:Place F K=>w.val t<1)
 let centerOf:{w:Place F K // w.val t<1} ↪ (Ideal.primesOver p B):=
  ⟨fun w=>center ht w.val w.property,mdz ht⟩
 let weight (P:Ideal.primesOver p B):=P.val.ramificationIdx A*P.val.inertiaDeg A
 calc
  lVk S x= ∑w∈T,residueDegree w.val*lVn w.val x:=by
   dsimp only[T]
   rw[Finset.sum_subtype_eq_sum_filter (fun w:Place F K=>residueDegree w*lVn w x)]
   unfold lVk
   symm
   refine Finset.sum_subset (Finset.filter_subset _ _) ?_
   intro w hwS hw
   have h:w.val x≤1:=by
    by_contra! h
    exact hw (Finset.mem_filter.mpr ⟨hwS,by
     change w.val x⁻¹<1
     rw[map_inv₀]
     exact inv_lt_one_of_one_lt₀ h⟩)
   simp[mea w h]
  _= ∑P∈T.map centerOf,weight P:=by
   rw[Finset.sum_map]
   apply Finset.sum_congr rfl
   intro w _
   have ho:=mdA ht w.val w.property
   have hlog:(-WithZero.log (w.val.val t)).toNat=lVn w.val x:=by
    simp[t,lVn,map_inv₀,WithZero.log_inv]
   rw[hlog] at ho
   change _=weight (center ht w.val w.property)
   rw[mdB ht w.val w.property,ho]
   exact Nat.mul_comm _ _
  _≤ ∑P:Ideal.primesOver p B,weight P:=
   Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>Nat.zero_le _)
  _=Module.finrank A B:=Ideal.sum_ramification_inertia_eq_finrank p B
  _=Module.finrank L K:=IsIntegralClosure.rank A L K B
  _=_:=congrArg (fun M:IntermediateField F K=>Module.finrank M K) hL
end
end mdv
end
end
