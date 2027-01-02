-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart176
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace dRp.adI
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
section
set_option maxHeartbeats 1950000
set_option maxRecDepth 14000
noncomputable section
open dZX.dZY.kbM (kbL keb kec kfm kfn)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open a6C (L a7X)
open dZW (ftJ SeedField dZ0 dZR kfk d0b kfX kbG kfL ke9 kfW)
open dZX.dZY (dZ1 fuu kbT ftH hasse2 kdH kdI kdJ kdL kdK ftU ft0 ftM ftL ft7 kc7 kc6 kgc kco kfT kb1 kdn)
open dRo.dRr (ftm ftI ftK ftx fup fuq fur khc)
open dRo.dRq
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
theorem mBC{h Lpole:ℕ}{D:dZ0 h}(Crt:dZR D)
  (i:Fin 2){P0:dZ1}(hP:khl (D.block i) (fuC i Crt) Lpole P0)
  {z:K}{S:Polynomial K}(hres:kbG D z S)(F:Polynomial L)
  (hF:D.block i∣F-a7X S):
  (D.block i)^Lpole∣atL P0 z F:=by
 have hP0:(MvPolynomial.C (((D.block i).map (algebraMap L SeedField))^Lpole):fuu) ∣
   fuv (D.block i) (fuC i Crt) P0:=by rw[map_pow];exact hP
 have hdvd:(Crt.denominator i).eval (kfX z i)≠0:=
  Crt.regular i (kfX z i) (hres i).1
 let evSingle:Polynomial L:=
  ((Crt.denominator i).eval (kfX z i))⁻¹ •
   (Crt.abE i).map (Polynomial.evalRingHom (kfX z i))
 have k5q:D.block i∣a7X S-evSingle:=by
  have hi:=(hres i).2
  have hcop:=(hres i).1
  have hcr:D.block i∣kfL D i (kfX z i) *
    (Crt.abE i).map (Polynomial.evalRingHom (kfX z i)) +
    Polynomial.C ((Crt.denominator i).eval (kfX z i)*kfX z i)*D.offset i:=by
   obtain⟨q,hq⟩:=Crt.congruence i
   refine⟨q.map (Polynomial.evalRingHom (kfX z i)), ?_⟩
   have h1:=congrArg (Polynomial.map (Polynomial.evalRingHom (kfX z i))) hq
   simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_map,Polynomial.map_C] at h1
   have hfix:(Polynomial.evalRingHom (kfX z i)).comp Polynomial.C=RingHom.id L:=by
    ext a;simp
   simpa[kfL,hfix] using h1
  have hscaled:D.block i∣kfL D i (kfX z i) *
    (Polynomial.C ((Crt.denominator i).eval (kfX z i))*a7X S -
     (Crt.abE i).map (Polynomial.evalRingHom (kfX z i))):=by
   have hmul:=dvd_mul_of_dvd_right hi (Polynomial.C ((Crt.denominator i).eval (kfX z i)))
   have hsub:=dvd_sub hmul hcr
   have hring:kfL D i (kfX z i) *
     (Polynomial.C ((Crt.denominator i).eval (kfX z i))*a7X S -
      (Crt.abE i).map (Polynomial.evalRingHom (kfX z i))) =
     Polynomial.C ((Crt.denominator i).eval (kfX z i)) *
      (kfL D i (kfX z i)*a7X S+Polynomial.C (kfX z i)*D.offset i) -
     (kfL D i (kfX z i)*(Crt.abE i).map (Polynomial.evalRingHom (kfX z i)) +
      Polynomial.C ((Crt.denominator i).eval (kfX z i)*kfX z i)*D.offset i):=by
    rw[map_mul];ring
   rw[hring];exact hsub
  have hmuli:=hcop.symm.dvd_of_dvd_mul_left hscaled
  have hinv:=dvd_mul_of_dvd_right hmuli (Polynomial.C ((Crt.denominator i).eval (kfX z i))⁻¹)
  have heq:a7X S-evSingle =
    Polynomial.C ((Crt.denominator i).eval (kfX z i))⁻¹ *
     (Polynomial.C ((Crt.denominator i).eval (kfX z i))*a7X S -
      (Crt.abE i).map (Polynomial.evalRingHom (kfX z i))):=by
   dsimp only[evSingle]
   rw[Polynomial.smul_eq_C_mul,mul_sub, ←mul_assoc, ←map_mul,inv_mul_cancel₀ hdvd,
    map_one,one_mul]
  rw[heq];exact hinv
 have hcong':D.block i∣F-evSingle:=by
  simpa only[sub_add_sub_cancel] using dvd_add hF k5q
 obtain⟨Q,hQ⟩:=hcong'
 have hsL:F=D.block i*Q+evSingle:=by rw[←hQ,sub_add_cancel]
 let Rz:Subring SeedField:=
  { carrier:={x | ∃a b:ftJ,kc7 z b≠0 ∧
     x=algebraMap ftJ SeedField a/algebraMap ftJ SeedField b}
    mul_mem':=by
     rintro _ _ ⟨a₁,b₁,hb₁,rfl⟩ ⟨a₂,b₂,hb₂,rfl⟩
     exact⟨a₁*a₂,b₁*b₂,by rw[map_mul];exact mul_ne_zero hb₁ hb₂,
      by rw[map_mul,map_mul];ring⟩
    one_mem':=⟨1,1,by simp,by simp⟩
    add_mem':=by
     rintro _ _ ⟨a₁,b₁,hb₁,rfl⟩ ⟨a₂,b₂,hb₂,rfl⟩
     have hb₁':algebraMap ftJ SeedField b₁≠0:=fun h=>
      hb₁ (by have:=IsFractionRing.injective ftJ SeedField (h.trans (map_zero _).symm);simp[this])
     have hb₂':algebraMap ftJ SeedField b₂≠0:=fun h=>
      hb₂ (by have:=IsFractionRing.injective ftJ SeedField (h.trans (map_zero _).symm);simp[this])
     refine⟨a₁*b₂+a₂*b₁,b₁*b₂,by rw[map_mul];exact mul_ne_zero hb₁ hb₂, ?_⟩
     rw[map_add,map_mul,map_mul,map_mul];field_simp [hb₁',hb₂']
    zero_mem':=⟨0,1,by simp,by simp⟩
    neg_mem':=by
     rintro _ ⟨a,b,hb,rfl⟩
     exact⟨-a,b,hb,by rw[map_neg,neg_div]⟩ }
 have hspec_wd (a₁ b₁ a₂ b₂:ftJ) (hb₁:kc7 z b₁≠0) (hb₂:kc7 z b₂≠0)
   (heq:algebraMap ftJ SeedField a₁/algebraMap ftJ SeedField b₁ =
    algebraMap ftJ SeedField a₂/algebraMap ftJ SeedField b₂):
   kc7 z a₁/kc7 z b₁=kc7 z a₂/kc7 z b₂:=by
  have hb₁':algebraMap ftJ SeedField b₁≠0:=fun h=>
   hb₁ (by have:=IsFractionRing.injective ftJ SeedField (h.trans (map_zero _).symm);simp[this])
  have hb₂':algebraMap ftJ SeedField b₂≠0:=fun h=>
   hb₂ (by have:=IsFractionRing.injective ftJ SeedField (h.trans (map_zero _).symm);simp[this])
  have hmul:algebraMap ftJ SeedField (a₁*b₂)=algebraMap ftJ SeedField (a₂*b₁):=by
   rw[map_mul,map_mul];exact(div_eq_div_iff hb₁' hb₂').mp heq
  have hpoly:a₁*b₂=a₂*b₁:=IsFractionRing.injective ftJ SeedField hmul
  have hev:kc7 z a₁*kc7 z b₂=kc7 z a₂*kc7 z b₁:=by
   simpa[map_mul] using congrArg (kc7 z) hpoly
  exact(div_eq_div_iff hb₁ hb₂).mpr hev
 let specZ:Rz →+* L:=
  { toFun:=fun x=>kc7 z x.2.choose/kc7 z x.2.choose_spec.choose
    map_one':=by
     have h:=hspec_wd _ _ 1 1 (one_mem Rz).choose_spec.choose_spec.1 (by simp)
      ((one_mem Rz).choose_spec.choose_spec.2.symm.trans (by simp))
     simpa using h
    map_mul':=fun x y=>by
     have h:=hspec_wd _ _ (x.2.choose*y.2.choose)
      (x.2.choose_spec.choose*y.2.choose_spec.choose)
      (mul_mem x.2 y.2).choose_spec.choose_spec.1
      (by rw[map_mul];exact mul_ne_zero x.2.choose_spec.choose_spec.1 y.2.choose_spec.choose_spec.1)
      ((mul_mem x.2 y.2).choose_spec.choose_spec.2.symm.trans (by
       have hx:=x.2.choose_spec.choose_spec.2
       have hy:=y.2.choose_spec.choose_spec.2
       calc (x:SeedField)*(y:SeedField)
         = (algebraMap ftJ SeedField x.2.choose/algebraMap ftJ SeedField x.2.choose_spec.choose) *
          (algebraMap ftJ SeedField y.2.choose/algebraMap ftJ SeedField y.2.choose_spec.choose):=
           congrArg₂ (· * ·) hx hy
        _=_:=by rw[map_mul,map_mul];ring))
     simpa[map_mul,div_mul_div_comm] using h
    map_zero':=by
     have h:=hspec_wd _ _ 0 1 (zero_mem Rz).choose_spec.choose_spec.1 (by simp)
      ((zero_mem Rz).choose_spec.choose_spec.2.symm.trans (by simp))
     simpa using h
    map_add':=fun x y=>by
     have hb₁:=x.2.choose_spec.choose_spec.1
     have hb₂:=y.2.choose_spec.choose_spec.1
     have hb₁':algebraMap ftJ SeedField x.2.choose_spec.choose≠0:=fun h=>
      hb₁ (by have:=IsFractionRing.injective ftJ SeedField (h.trans (map_zero _).symm);simp[this])
     have hb₂':algebraMap ftJ SeedField y.2.choose_spec.choose≠0:=fun h=>
      hb₂ (by have:=IsFractionRing.injective ftJ SeedField (h.trans (map_zero _).symm);simp[this])
     have h:=hspec_wd _ _
      (x.2.choose*y.2.choose_spec.choose+y.2.choose*x.2.choose_spec.choose)
      (x.2.choose_spec.choose*y.2.choose_spec.choose)
      (add_mem x.2 y.2).choose_spec.choose_spec.1
      (by rw[map_mul];exact mul_ne_zero hb₁ hb₂)
      ((add_mem x.2 y.2).choose_spec.choose_spec.2.symm.trans (by
       have hx:=x.2.choose_spec.choose_spec.2
       have hy:=y.2.choose_spec.choose_spec.2
       calc (x:SeedField)+(y:SeedField)
         = (algebraMap ftJ SeedField x.2.choose/algebraMap ftJ SeedField x.2.choose_spec.choose) +
          (algebraMap ftJ SeedField y.2.choose/algebraMap ftJ SeedField y.2.choose_spec.choose):=
           congrArg₂ (· + ·) hx hy
        _=_:=by rw[map_add,map_mul,map_mul,map_mul];field_simp [hb₁',hb₂']))
     rw[h,map_add,map_mul,map_mul,map_mul];field_simp [hb₁,hb₂] }
 let toRzSeed:ftJ →+* Rz:=
  { toFun:=fun a=>⟨algebraMap ftJ SeedField a,⟨a,1,by simp,by simp⟩⟩
    map_one':=by apply Subtype.ext;simp
    map_mul':=fun _ _=>by apply Subtype.ext;simp
    map_zero':=by apply Subtype.ext;simp
    map_add':=fun _ _=>by apply Subtype.ext;simp }
 let toRzL:L →+* Rz:=toRzSeed.comp MvPolynomial.C
 have hspec_alg (a:ftJ):specZ (toRzSeed a)=kc7 z a:=by
  have h:=hspec_wd _ _ a 1 (toRzSeed a).2.choose_spec.choose_spec.1 (by simp)
   ((toRzSeed a).2.choose_spec.choose_spec.2.symm.trans (by simp[toRzSeed]))
  change kc7 z _/kc7 z _=kc7 z a
  simpa using h
 have hspec_L (c:L):specZ (toRzL c)=c:=by
  simpa[toRzL,kc7] using hspec_alg (MvPolynomial.C c)
 have hden_mem:(kfW i (Crt.denominator i))⁻¹∈Rz:=by
  refine⟨1,(Crt.denominator i).eval₂ MvPolynomial.C (MvPolynomial.X i), ?_, ?_⟩
  · rw[kc7,Polynomial.hom_eval₂]
    have h1:(MvPolynomial.aeval (kfX z)).toRingHom.comp MvPolynomial.C=RingHom.id L:=by
     ext c;simp
    have h2:(MvPolynomial.aeval (kfX z)).toRingHom (MvPolynomial.X i:ftJ)=kfX z i:=by
     simp
    rw[h1,h2];exact hdvd
  · rw[map_one,one_div];congr 1
    rw[kfW,Polynomial.aeval_def,Polynomial.hom_eval₂]
    have hcomp:(algebraMap ftJ SeedField).comp MvPolynomial.C=algebraMap L SeedField:=by
     ext c;exact(IsScalarTower.algebraMap_apply L ftJ SeedField c).symm
    rw[hcomp]
 let HRz:Polynomial Rz:=(D.block i).map toRzL
 let liftRz:Polynomial Rz:=
  (⟨(kfW i (Crt.denominator i))⁻¹,hden_mem⟩:Rz) •
   (Crt.abE i).map (Polynomial.eval₂RingHom toRzL (toRzSeed (MvPolynomial.X i)))
 have hHRz_map:HRz.map Rz.subtype=(D.block i).map (algebraMap L SeedField):=by
  rw[Polynomial.map_map]
  apply congrArg (fun φ:L →+* SeedField=>(D.block i).map φ)
  ext c;exact(IsScalarTower.algebraMap_apply L ftJ SeedField c).symm
 have hHRz_spec:HRz.map specZ=D.block i:=by
  rw[Polynomial.map_map,show specZ.comp toRzL=RingHom.id L from RingHom.ext hspec_L,Polynomial.map_id]
 have hliftRz_map:liftRz.map Rz.subtype=fuC i Crt:=by
  simp only[liftRz,fuC,Polynomial.map_smul,Polynomial.map_map]
  congr 1
  exact congrArg (fun φ:Polynomial L →+* SeedField=>(Crt.abE i).map φ) (RingHom.ext fun f=>by
   change Rz.subtype (f.eval₂ toRzL (toRzSeed (MvPolynomial.X i)))=kfW i f
   rw[Polynomial.hom_eval₂,kfW,Polynomial.aeval_def];rfl)
 have hliftRz_spec:liftRz.map specZ=evSingle:=by
  simp only[liftRz,evSingle,Polynomial.map_smul,Polynomial.map_map]
  congr 1
  · have hsf:kfW i (Crt.denominator i) =
      algebraMap ftJ SeedField ((Crt.denominator i).eval₂ MvPolynomial.C (MvPolynomial.X i)):=by
     rw[kfW,Polynomial.aeval_def,Polynomial.hom_eval₂]
     have hcomp:(algebraMap ftJ SeedField).comp MvPolynomial.C=algebraMap L SeedField:=by
      ext c;exact(IsScalarTower.algebraMap_apply L ftJ SeedField c).symm
     rw[hcomp]
    have hev:kc7 z ((Crt.denominator i).eval₂ MvPolynomial.C (MvPolynomial.X i)) =
      (Crt.denominator i).eval (kfX z i):=by
     rw[kc7,Polynomial.hom_eval₂]
     have h1:(MvPolynomial.aeval (kfX z)).toRingHom.comp MvPolynomial.C=RingHom.id L:=by
      ext c;simp
     have h2:(MvPolynomial.aeval (kfX z)).toRingHom (MvPolynomial.X i:ftJ)=kfX z i:=by
      simp
     rw[h1,h2];rfl
    have h1:=hspec_wd _ _ 1 ((Crt.denominator i).eval₂ MvPolynomial.C (MvPolynomial.X i))
     hden_mem.choose_spec.choose_spec.1 (by rw[hev];exact hdvd)
     (hden_mem.choose_spec.choose_spec.2.symm.trans (by rw[hsf,map_one,one_div]))
    change kc7 z _/kc7 z _=_
    simpa[hev] using h1
  · exact congrArg (fun φ:Polynomial L →+* L=>(Crt.abE i).map φ) (RingHom.ext fun f=>by
     change specZ (f.eval₂ toRzL (toRzSeed (MvPolynomial.X i)))=f.eval (kfX z i)
     rw[Polynomial.hom_eval₂]
     have h1:specZ.comp toRzL=RingHom.id L:=RingHom.ext hspec_L
     have h2:specZ (toRzSeed (MvPolynomial.X i))=kfX z i:=by
      simpa[toRzSeed,kc7] using hspec_alg (MvPolynomial.X i)
     rw[h1,h2];rfl)
 let PRz:MvPolynomial (Fin 3) (Polynomial Rz):=
  kdn HRz liftRz (MvPolynomial.map (Polynomial.mapRingHom toRzSeed) P0)
 have hPRz_map:MvPolynomial.map (Polynomial.mapRingHom Rz.subtype) PRz =
   fuv (D.block i) (fuC i Crt) P0:=by
  have hhom:((MvPolynomial.map (Polynomial.mapRingHom Rz.subtype)).comp
     ((kdn HRz liftRz).toRingHom.comp (MvPolynomial.map (Polynomial.mapRingHom toRzSeed)))) =
    (fuv (D.block i) (fuC i Crt)).toRingHom:=by
   apply MvPolynomial.ringHom_ext
   · intro p
     rw[RingHom.comp_apply,RingHom.comp_apply,MvPolynomial.map_C]
     change MvPolynomial.map (Polynomial.mapRingHom Rz.subtype)
       (kdn HRz liftRz (MvPolynomial.C ((Polynomial.mapRingHom toRzSeed) p))) =
      fuv (D.block i) (fuC i Crt) (MvPolynomial.C p)
     have h1:kdn HRz liftRz (MvPolynomial.C ((Polynomial.mapRingHom toRzSeed) p)) =
       MvPolynomial.C ((Polynomial.mapRingHom toRzSeed) p):=by
      unfold kdn;rw[MvPolynomial.aeval_C];rfl
     have h2:fuv (D.block i) (fuC i Crt) (MvPolynomial.C p) =
       MvPolynomial.C (p.map (algebraMap ftJ SeedField)):=by
      change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C p)=_;rw[MvPolynomial.eval₂Hom_C];rfl
     rw[h1,h2,MvPolynomial.map_C]
        -- Compare just the coefficient maps before applying the constant embedding.
     refine congrArg (MvPolynomial.C (σ:=Fin 3) (R:=Polynomial SeedField)) ?_
     rw[Polynomial.coe_mapRingHom,Polynomial.coe_mapRingHom,Polynomial.map_map]
     rfl
   · intro j
     rw[RingHom.comp_apply,RingHom.comp_apply,MvPolynomial.map_X]
     change MvPolynomial.map (Polynomial.mapRingHom Rz.subtype)
       (kdn HRz liftRz (MvPolynomial.X j)) =
      fuv (D.block i) (fuC i Crt) (MvPolynomial.X j)
     fin_cases j
     · change MvPolynomial.map (Polynomial.mapRingHom Rz.subtype) (kdn HRz liftRz (MvPolynomial.X 0)) =
        fuv (D.block i) (fuC i Crt) (MvPolynomial.X 0)
       have h1:kdn HRz liftRz (MvPolynomial.X 0) =
         MvPolynomial.C HRz*MvPolynomial.X 0+MvPolynomial.C liftRz:=by
        unfold kdn;rw[MvPolynomial.aeval_X];rfl
       have h2:fuv (D.block i) (fuC i Crt) (MvPolynomial.X 0) =
         MvPolynomial.C ((D.block i).map (algebraMap L SeedField))*MvPolynomial.X 0 +
          MvPolynomial.C (fuC i Crt):=by
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0)=_;rw[MvPolynomial.eval₂Hom_X'];rfl
       rw[h1,h2,map_add,map_mul,MvPolynomial.map_C,MvPolynomial.map_C,MvPolynomial.map_X,
        Polynomial.coe_mapRingHom,hHRz_map,hliftRz_map]
     · change MvPolynomial.map (Polynomial.mapRingHom Rz.subtype) (kdn HRz liftRz (MvPolynomial.X 1)) =
        fuv (D.block i) (fuC i Crt) (MvPolynomial.X 1)
       have h1:kdn HRz liftRz (MvPolynomial.X 1) =
         MvPolynomial.C HRz*MvPolynomial.X 1+MvPolynomial.C HRz.derivative*MvPolynomial.X 0 +
          MvPolynomial.C liftRz.derivative:=by
        unfold kdn;rw[MvPolynomial.aeval_X];rfl
       have h2:fuv (D.block i) (fuC i Crt) (MvPolynomial.X 1) =
         MvPolynomial.C ((D.block i).map (algebraMap L SeedField))*MvPolynomial.X 1 +
          MvPolynomial.C ((D.block i).map (algebraMap L SeedField)).derivative*MvPolynomial.X 0 +
          MvPolynomial.C (fuC i Crt).derivative:=by
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1)=_;rw[MvPolynomial.eval₂Hom_X'];rfl
       rw[h1,h2,map_add,map_add,map_mul,map_mul,MvPolynomial.map_C,MvPolynomial.map_C,
        MvPolynomial.map_C,MvPolynomial.map_X,MvPolynomial.map_X,Polynomial.coe_mapRingHom,
        ←Polynomial.derivative_map, ←Polynomial.derivative_map,hHRz_map,hliftRz_map]
     · change MvPolynomial.map (Polynomial.mapRingHom Rz.subtype) (kdn HRz liftRz (MvPolynomial.X 2)) =
        fuv (D.block i) (fuC i Crt) (MvPolynomial.X 2)
       have h1:kdn HRz liftRz (MvPolynomial.X 2) =
         MvPolynomial.C HRz*MvPolynomial.X 2+MvPolynomial.C HRz.derivative*MvPolynomial.X 1 +
          MvPolynomial.C (hasse2 HRz)*MvPolynomial.X 0+MvPolynomial.C (hasse2 liftRz):=by
        unfold kdn;rw[MvPolynomial.aeval_X];rfl
       have h2:fuv (D.block i) (fuC i Crt) (MvPolynomial.X 2) =
         MvPolynomial.C ((D.block i).map (algebraMap L SeedField))*MvPolynomial.X 2 +
          MvPolynomial.C ((D.block i).map (algebraMap L SeedField)).derivative*MvPolynomial.X 1 +
          MvPolynomial.C (hasse2 ((D.block i).map (algebraMap L SeedField)))*MvPolynomial.X 0 +
          MvPolynomial.C (hasse2 (fuC i Crt)):=by
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2)=_;rw[MvPolynomial.eval₂Hom_X'];rfl
       rw[h1,h2,map_add,map_add,map_add,map_mul,map_mul,map_mul,MvPolynomial.map_C,
        MvPolynomial.map_C,MvPolynomial.map_C,MvPolynomial.map_C,MvPolynomial.map_X,
        MvPolynomial.map_X,MvPolynomial.map_X,Polynomial.coe_mapRingHom,
        ←Polynomial.derivative_map, ←kdK, ←kdK,hHRz_map,hliftRz_map]
  exact RingHom.congr_fun hhom P0
 have hHRz_monic:(HRz^Lpole).Monic:=((D.monic i).map toRzL).pow Lpole
 have hdvd_Rz:MvPolynomial.C (HRz^Lpole)∣PRz:=by
  have hcoeff:∀e,HRz^Lpole∣PRz.coeff e:=by
   intro e
   obtain⟨W0,hW0⟩:=hP0
   have hsf:((D.block i).map (algebraMap L SeedField))^Lpole∣(fuv (D.block i) (fuC i Crt) P0).coeff e:=by
    rw[hW0,MvPolynomial.coeff_C_mul];exact dvd_mul_right _ _
   rw[←hPRz_map,MvPolynomial.coeff_map] at hsf
   have hrem:(PRz.coeff e) %ₘ (HRz^Lpole)=0:=by
    apply Polynomial.map_injective Rz.subtype Subtype.val_injective
    rw[Polynomial.map_zero,Polynomial.map_modByMonic _ hHRz_monic,Polynomial.map_pow,hHRz_map]
    exact(Polynomial.modByMonic_eq_zero_iff_dvd (((D.monic i).map (algebraMap L SeedField)).pow Lpole)).mpr hsf
   exact(Polynomial.modByMonic_eq_zero_iff_dvd hHRz_monic).mp hrem
  refine⟨∑e∈PRz.support,MvPolynomial.monomial e ((PRz.coeff e) /ₘ (HRz^Lpole)), ?_⟩
  apply MvPolynomial.ext;intro e
  rw[MvPolynomial.coeff_C_mul,MvPolynomial.coeff_sum]
  simp only[MvPolynomial.coeff_monomial,Finset.sum_ite_eq',MvPolynomial.mem_support_iff]
  split_ifs with he
  · have hd:=(Polynomial.modByMonic_eq_zero_iff_dvd hHRz_monic).mpr (hcoeff e)
    have hdiv:=Polynomial.modByMonic_add_div (PRz.coeff e) (HRz^Lpole)
    rw[hd,zero_add] at hdiv;exact hdiv.symm
  · simp[show PRz.coeff e=0 by simpa using he]
 let evQ:MvPolynomial (Fin 3) (Polynomial Rz) →+* Polynomial L:=
  MvPolynomial.eval₂Hom (Polynomial.mapRingHom specZ) ![Q,Q.derivative,hasse2 Q]
 have hevQ_PRz:evQ PRz=atL P0 z F:=by
  have hhom:evQ.comp ((kdn HRz liftRz).toRingHom.comp
     (MvPolynomial.map (Polynomial.mapRingHom toRzSeed))) =
    MvPolynomial.eval₂Hom (Polynomial.mapRingHom (kc7 z))
     ![F,(F).derivative,hasse2 (F)]:=by
   apply MvPolynomial.ringHom_ext
   · intro f
     rw[RingHom.comp_apply,RingHom.comp_apply,MvPolynomial.map_C]
     have h1:kdn HRz liftRz (MvPolynomial.C ((Polynomial.mapRingHom toRzSeed) f)) =
       MvPolynomial.C ((Polynomial.mapRingHom toRzSeed) f):=by
      unfold kdn;rw[MvPolynomial.aeval_C];rfl
     change evQ (kdn HRz liftRz (MvPolynomial.C ((Polynomial.mapRingHom toRzSeed) f))) =
      MvPolynomial.eval₂Hom (Polynomial.mapRingHom (kc7 z))
       ![F,(F).derivative,hasse2 (F)] (MvPolynomial.C f)
     rw[h1,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_C,Polynomial.coe_mapRingHom,
      Polynomial.coe_mapRingHom,Polynomial.coe_mapRingHom,Polynomial.map_map]
     exact congrArg (fun φ:ftJ →+* L=>f.map φ) (RingHom.ext fun a=>hspec_alg a)
   · intro j
     fin_cases j
     · simp[kdn,evQ,hHRz_spec,hliftRz_spec,hsL]
     · simp[kdn,evQ, ←Polynomial.derivative_map,hHRz_spec,hliftRz_spec,hsL,
        Polynomial.derivative_add,Polynomial.derivative_mul];ring
     · simp[kdn,evQ, ←Polynomial.derivative_map, ←kdK,hHRz_spec,
        hliftRz_spec,hsL,kdJ,kdL]
  exact RingHom.congr_fun hhom P0
 rw[←hevQ_PRz]
 have hd:=map_dvd evQ hdvd_Rz
 simpa[evQ,Polynomial.map_pow,hHRz_spec] using hd
end
end
section
set_option maxHeartbeats 700000
set_option maxRecDepth 14000
noncomputable section
open dZX.dZY.kbM (kbL keb kec kfm kfn)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open a6C (L a7X)
open dZW (ftJ SeedField dZ0 dZR kfk d0b kfX kbG kfL ke9 kfW)
open dZX.dZY (dZ1 fuu kbT ftH hasse2 kdH kdI kdJ kdL kdK ftU ft0 ftM ftL ft7 kc7 kc6 kgc kco kfT kb1 kdn)
open dRo.dRr (ftm ftI ftK ftx fup fuq fur khc)
open dRo.dRq
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
open dZV (lEy Row jet dZZ j4k)
open kbI (line hOl kcp ke6)
variable{D w t u A₀ A₁ k W m τ:ℕ}{P:dZ1}
open ieG (akH kei beZ keh)
variable{word:I→ L}{S T:ℕ}{z:K}{f:Polynomial K}
variable{h a b g n v:ℕ}{Dpole:dZ0 h}{Crt:dZR Dpole}
theorem aFp(n h a b:ℕ):
  2*h*n≤(n-3*a)*h+(n-3*b)*h+3*h*(a+b):=by
 have h₀:=Nat.mul_le_mul_right h (show n≤(n-3*a)+3*a by omega)
 have h₁:=Nat.mul_le_mul_right h (show n≤(n-3*b)+3*b by omega)
 nlinarith
theorem mBD{r l G:ℕ}
  (hP:P∈fub D w t u A₀ A₁ k W)(hk:2≤k)
  (hW:0<W)(hp:P∈ft7 word S)(hdeg:(a7X f).natDegree≤k)
  (akt:Finset I)(hcard:T≤akt.card)
  (hhits:∀j∈akt,(a7X f).eval (d0b j)=word j)
  (hres:kbG Dpole z f)(hnode:∀i j,(Dpole.block i).eval (d0b j)≠0)
  (h0:P∈ful Crt 0 n g)
  (h1:P∈ful Crt 1 n G)
  (hr:r≤g)(hl:l≤G)
  (hsize:T+2*h+2≤k+τ)
  (hbase:W+v≤S*T+2*h*n)
  (ad3:τ*m+3*h*(a+b)≤v):
  dZZ (specialize (mixed a b (mixed r l P)) z) (a7X f) (m+1):=by
 let H:=kfk Dpole
 let B:=Dpole.block 0^(n-3*a)*Dpole.block 1^(n-3*b)
 have m0:=(Dpole.monic 0).ne_zero
 have m1:=(Dpole.monic 1).ne_zero
 have hH:H≠0:=mul_ne_zero m0 m1
 have hB:B≠0:=mul_ne_zero (pow_ne_zero _ m0) (pow_ne_zero _ m1)
 apply a6O (τ:=τ) (kex (kex hP r l) a b) hk hW (keC (keC hp r l) a b) hdeg akt hcard hhits hH hB
 · intro j
   rw[show B=_ from rfl,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_pow]
   exact mul_ne_zero (pow_ne_zero _ (hnode 0 j)) (pow_ne_zero _ (hnode 1 j))
 · intro F hF
   apply(Dpole.coprime.pow (m:=n-3*a) (n:=n-3*b)).mul_dvd
   · exact mBC Crt 0 (mBu h0 hr l a b) hres F ((dvd_mul_right _ _).trans hF)
   · exact mBC Crt 1 (mBA h1 hl r a b) hres F ((dvd_mul_left _ _).trans hF)
 · change T+(Dpole.block 0*Dpole.block 1).natDegree+2≤k+τ
   rw[Polynomial.natDegree_mul m0 m1,
    Dpole.degree 0,Dpole.degree 1];omega
 · rw[show B=_ from rfl,Polynomial.natDegree_mul (pow_ne_zero _ m0) (pow_ne_zero _ m1),
    Polynomial.natDegree_pow,Polynomial.natDegree_pow,Dpole.degree 0,Dpole.degree 1]
   have:=aFp n h a b
   omega
end
end
end dRp.adI
