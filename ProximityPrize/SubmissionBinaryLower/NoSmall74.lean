import ProximityPrize.SubmissionBinaryLower.NoSmall73
import ProximityPrize.SubmissionBinaryLower.Unit67
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 36000000
set_option maxRecDepth 22000
namespace ProximityPrize.SubmissionBinaryLower.ucG.A74
open Polynomial ucw J65
open A73 (V AmU sc Cpu Ef1 val Br5 AJp vsc)
noncomputable section
variable {F:Type} [Field F] [CharP F 2] (η:BF64→+*F)
private def nt (j:ℕ):BF64:=pI Ai1 j
private theorem low (U:F[X]) (i j:ℕ) (h:i<j):
 (U^(2^j)).coeff (2^i)=0:=by
 by_contra nz
 obtain ⟨k,e,_⟩:=uiL U j _ nz
 have pos:k≠0:=by intro z;rw[z,zero_mul] at e;exact (pow_ne_zero i (by decide:(2:ℕ)≠0)) e
 have gt:2^i<2^j:=Nat.pow_lt_pow_right (by decide) h
 exact (not_le.mpr gt) (e.symm ▸ (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero pos)))
private theorem Jjp (U:F[X]) (i j:ℕ) (h:j<=i):
 (U^(2^j)).coeff (2^i)=(U.coeff (2^(i-j)))^(2^j):=by
 have eq:2^i=2^(i-j)*2^j:=by rw[<-pow_add,Nat.sub_add_cancel h]
 rw[eq,AEK]
private def atU (U:F[X]) (j:ℕ):F:=U.coeff (2^j)
private theorem K9 (U:F[X]) (x y z:F)
 (eq:linear η Ai1=U+C x*U^64+C y*U^128+C z*U^256) (j:ℕ):
 atU U j=η (nt j)+x*(if 6<=j then atU U (j-6) else 0)^64+
 y*(if 7<=j then atU U (j-7) else 0)^128+z*(if 8<=j then atU U (j-8) else 0)^256:=by
 have obs:=congrArg (fun p:F[X]=>p.coeff (2^j)) eq
 simp only[coeff_add,coeff_C_mul,uek] at obs
 have sh (i:ℕ):(U^(2^i)).coeff (2^j)=(if i<=j then atU U (j-i) else 0)^(2^i):=by
  split
  .exact Jjp U j i (by assumption)
  rw[low U j i (by omega),zero_pow (by positivity)]
 have a:=sh 6
 have b:=sh 7
 have c:=sh 8
 norm_num only [Nat.reducePow] at a b c
 rw[a,b,c] at obs
 unfold atU nt at*
 rw[obs]
 ring_nf
 simp [CharTwo.two_eq_zero]
private def times (u:V) (n:ℕ):V:=u.map (fun x=>AmU x n)
private def vp (u:List F) (n:ℕ):List F:=u.map (·^(2^n))
private def AAq (x y z:F):List F:=[1,x,y,z,x*x^64]
private def coords (x y z:F):List F:=
 let w:=AAq x y z
 w++(vp w 6).map (x*·)++(vp w 7).map (y*·)++(vp w 8).map (z*·)
private def mix:V ->List V ->V
 | a::as,p::ps=>A73.plus (sc a p) (mix as ps)
 | _,_=>[]
private theorem L5 (us:List F) (ps:List V) (hs:∀p∈ps,val η us p=0) (a:V):
 val η us (mix a ps)=0:=by
 induction ps generalizing a with
 | nil=>cases a<;>cases us<;>rfl
 | cons p ps ih=>
  cases a with
  | nil=>cases us<;>rfl
  | cons c cs=>
   rw[mix,Br5,vsc,hs p (by simp),ih (fun q h=>hs q (by simp [h])),mul_zero,add_zero]
private theorem Mp (us ws:List F) (p q:V) (h:p.length=us.length):
 val η (us++ws) (p++q)=val η us p+val η ws q:=by
 induction us generalizing p with
 | nil=>cases p<;>simp_all [val]
 | cons u us ih=>
  cases p with
  | nil=>simp at h
  | cons a p=>
   simp only[List.length_cons,Nat.succ.injEq] at h
   simp only [List.cons_append,val,ih p h,add_assoc]
private theorem four (x y z:F) (a b c d:V)
 (ha:a.length=5) (hb:b.length=5) (hc:c.length=5):
 val η (coords x y z) (a++b++c++d)=
 val η (AAq x y z) a+x*val η (vp (AAq x y z) 6) b+
 y*val η (vp (AAq x y z) 7) c+z*val η (vp (AAq x y z) 8) d:=by
 unfold coords
 dsimp only
 rw[Mp η _ _ _ _ (by simp[ha,hb,hc,AAq,vp]),Mp η _ _ _ _ (by simp[ha,hb,AAq,vp]),
   Mp η _ _ _ _ (by simp[ha,AAq]),Cpu,Cpu,Cpu]
private def block (j:ℕ) (a b c:V):V:=[nt j,0,0,0,0]++times a 6++times b 7++times c 8
private theorem Kj (x y z:F) (j:ℕ) (a b c:V) (ha:a.length=5) (hb:b.length=5):
 val η (coords x y z) (block j a b c)=
 η (nt j)+x*(val η (AAq x y z) a)^64+y*(val η (AAq x y z) b)^128+
 z*(val η (AAq x y z) c)^256:=by
 rw [block,four η x y z _ _ _ _ rfl (by simp[times,ha]) (by simp[times,hb])]
 unfold times vp
 rw[AJp,AJp,AJp]
 simp only [AAq,val,map_zero,zero_mul,mul_one,zero_add,add_zero]
 rfl
private def K5:V:=[0,0,0,0,0]
private def pad (a:V):V:=a++K5++K5++K5
private theorem Mx (x y z:F) (a:V) (ha:a.length=5):
 val η (coords x y z) (pad a)=val η (AAq x y z) a:=by
 rw [pad,four η x y z _ _ _ _ ha rfl rfl]
 simp [K5,AAq,vp,val]
private theorem Mr (u v:F) (h:u+v=0):u=v:=by
 calc
  u=(u+v)+v:=by rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
  _=v:=by rw[h,zero_add]
private def initial (j:ℕ):V:=[nt j,if 6<=j then AmU (nt (j-6)) 6 else 0,
 if 7<=j then AmU (nt (j-7)) 7 else 0,if 8<=j then AmU (nt (j-8)) 8 else 0,0]
private theorem AWy (U:F[X]) (x y z:F)
 (eq:linear η Ai1=U+C x*U^64+C y*U^128+C z*U^256) (j:ℕ) (hj:j<12):
 atU U j=val η (AAq x y z) (initial j):=by
 have base (i:ℕ) (hi:i<6):atU U i=η (nt i):=by
  rw[K9 η U x y z eq i,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  simp
 rw[K9 η U x y z eq j]
 simp only [AAq,initial,val,base (j-6) (by omega),base (j-7) (by omega),base (j-8) (by omega)]
 split_ifs<;>simp only [Ef1,map_zero,map_pow,add_zero,zero_mul,mul_zero,mul_one]<;>ring
private def u0:V:=[(HE 15106501456131604877),0,0,0,0]
private def u1:V:=[(HE 16495366075478174036),0,0,0,0]
private def u2:V:=[(HE 6968005807143142718),0,0,0,0]
private def u3:V:=[(HE 6599959795977431681),0,0,0,0]
private def u4:V:=[(HE 6318006798845402184),0,0,0,0]
private def u5:V:=[(HE 9920348466408400594),0,0,0,0]
private def u6:V:=[(HE 12386826283731707369),(HE 15776615452011589994),0,0,0]
private def u7:V:=[(HE 2627256842609167987),(HE 13079965823420167971),(HE 9006642936794939049),0,0]
private def u8:V:=[(HE 16505615542411941983),(HE 3162111720077805102),(HE 17485441863809030196),(HE 14155681268398310042),0]
private def u9:V:=[(HE 2605943247650469149),(HE 12007431837923591187),(HE 7756620742453914083),(HE 4768093570961159398),0]
private def u10:V:=[(HE 6281003321732852859),(HE 16458379890823481085),(HE 13315640513145187624),(HE 15777439607717336542),0]
private def u11:V:=[(HE 92055202510182831),(HE 7825478973355827276),(HE 645572570188276247),(HE 11588649885549773853),0]
private def u12:V:=[(HE 14619036158785730155),(HE 13655157781928194160),(HE 14656641305371851495),(HE 469314416085789630),(HE 7805619732006998022)]
private def u13:V:=[(HE 1235913781237606087),(HE 12148456916890081683),(HE 13175078209563284669),(HE 18297891247119922794),(HE 10973673401772121648)]
private def ZO:V:=block 12 u6 u5 u4
private def Mv:V:=block 13 u7 u6 u5
private def Qf:V:=block 14 u8 u7 u6
private def Rc:V:=block 15 u9 u8 u7
private def TZ:V:=block 16 u10 u9 u8
private def OO:V:=block 17 u11 u10 u9
private def W8:V:=block 18 u12 u11 u10
private def MQ:V:=block 19 u13 u12 u11
private def Ko:V:=block 20 K5 u13 u12
private def Om:V:=block 21 K5 K5 u13
private def e0:V:=[0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def e1:V:=[0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0]
private def e2:V:=[0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0]
private def e3:V:=[0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def a0:V:=[1,0,0,0,0]
private def b0:V:=[0,0,(HE 3300110141598072345),(HE 4615610298271840099),(HE 10478453638091005916)]
private def c0:V:=[(HE 13112298556776684924),(HE 7373640019778366787),(HE 826371217226197271),(HE 8180653664487064431),(HE 14880164432428536579)]
private def a1:V:=[0,1,0,0,0]
private def b1:V:=[0,0,(HE 6218139468512991169),(HE 2828704637206556170),(HE 3997111580157089143)]
private def c1:V:=[(HE 11002085349715013999),(HE 11947569815655368637),(HE 4600305130793814601),(HE 1493644923771679593),(HE 4330431542101896404)]
private def a2:V:=[0,0,1,0,0]
private def b2:V:=[0,0,(HE 16278650807296725),(HE 14534018710651628888),(HE 7337897441785654269)]
private def c2:V:=[(HE 11337211834311823053),(HE 2806375175304985758),(HE 12665155819038758041),(HE 2464403750496580632),(HE 9668932452486305410)]
private def a3:V:=[0,0,0,1,0]
private def b3:V:=[0,0,(HE 18336970565671812575),(HE 17332081121404902108),(HE 110099454525518337)]
private def c3:V:=[(HE 6794924158992749582),(HE 6156746517936171780),(HE 14739404204781931724),(HE 17136675309407512369),(HE 12288032746158340289)]
private def a4:V:=[0,0,0,0,1]
private def b4:V:=[0,0,(HE 6219179527913001596),(HE 3705916766057649570),(HE 11262559246686886497)]
private def c4:V:=[(HE 14184975041969630080),(HE 16726437554140634338),(HE 16943619632438668162),(HE 2425289189913916572),(HE 16187107866723964100)]
private def a5:V:=[0,0,0,0,0]
private def b5:V:=[1,0,(HE 17620525495454832476),(HE 9764648934813035375),(HE 8021697683071798117)]
private def c5:V:=[(HE 13698115228881407758),(HE 3330895656701519811),(HE 14258837916184122798),(HE 16811662322655525958),(HE 11347234560863371922)]
private def a6:V:=[0,0,0,0,0]
private def b6:V:=[0,1,(HE 5372564768084777044),(HE 10080192556262003736),(HE 18252108188386880389)]
private def c6:V:=[(HE 9146281341987753541),(HE 18443165528438565224),(HE 15243103649135821713),(HE 9662234720813496878),(HE 15195527286344428916)]
private def AJK (x y z:F) (w:List F) (a b c:V):Prop:=
 x*val η w a+y*val η (vp w 1) b+z*val η (vp w 2) c=0
private theorem ZT (U:F[X]) (x y z:F)
 (eq:linear η Ai1=U+C x*U^64+C y*U^128+C z*U^256)
 (bound:U.natDegree<16384):
 AJK η x y z (vp (AAq x y z) 6) a0 b0 c0/\
 AJK η x y z (vp (AAq x y z) 6) a1 b1 c1/\
 AJK η x y z (vp (AAq x y z) 6) a2 b2 c2/\
 AJK η x y z (vp (AAq x y z) 6) a3 b3 c3/\
 AJK η x y z (vp (AAq x y z) 6) a4 b4 c4/\
 AJK η x y z (vp (AAq x y z) 6) a5 b5 c5/\
 AJK η x y z (vp (AAq x y z) 6) a6 b6 c6:=by
 have high (j:ℕ) (lo:14<=j):atU U j=0:=by
  exact coeff_eq_zero_of_natDegree_lt (bound.trans_le (Nat.pow_le_pow_right (by decide:0<(2:ℕ)) lo))
 have zero:val η (AAq x y z) K5=0:=by simp [K5,val,AAq]
 have he0:val η (coords x y z) e0=0:=by
  simp [e0,coords,AAq,vp,val,CharTwo.add_self_eq_zero]
 have he1:val η (coords x y z) e1=0:=by
  simp [e1,coords,AAq,vp,val,CharTwo.add_self_eq_zero]
 have he2:val η (coords x y z) e2=0:=by
  simp [e2,coords,AAq,vp,val,CharTwo.add_self_eq_zero]
 have he3:val η (coords x y z) e3=0:=by
  simp [e3,coords,AAq,vp,val,CharTwo.add_self_eq_zero]
 have h4:atU U 4=val η (AAq x y z) u4:=by
  rw[AWy η U x y z eq 4 (by decide),show initial 4=u4 by decide+kernel]
 have h5:atU U 5=val η (AAq x y z) u5:=by
  rw[AWy η U x y z eq 5 (by decide),show initial 5=u5 by decide+kernel]
 have h6:atU U 6=val η (AAq x y z) u6:=by
  rw[AWy η U x y z eq 6 (by decide),show initial 6=u6 by decide+kernel]
 have h7:atU U 7=val η (AAq x y z) u7:=by
  rw[AWy η U x y z eq 7 (by decide),show initial 7=u7 by decide+kernel]
 have h8:atU U 8=val η (AAq x y z) u8:=by
  rw[AWy η U x y z eq 8 (by decide),show initial 8=u8 by decide+kernel]
 have h9:atU U 9=val η (AAq x y z) u9:=by
  rw[AWy η U x y z eq 9 (by decide),show initial 9=u9 by decide+kernel]
 have TD:atU U 10=val η (AAq x y z) u10:=by
  rw[AWy η U x y z eq 10 (by decide),show initial 10=u10 by decide+kernel]
 have Qr:atU U 11=val η (AAq x y z) u11:=by
  rw[AWy η U x y z eq 11 (by decide),show initial 11=u11 by decide+kernel]
 have N1:val η (coords x y z) Qf=0:=by
  have h:=K9 η U x y z eq 14
  rw[ite_eq_left (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at h
  norm_num only[Nat.reduceSub] at h
  rw[h8,h7,h6,high 14 (by decide)] at h
  rw[Qf,Kj η x y z _ _ _ _ rfl rfl]
  exact h.symm
 have N2:val η (coords x y z) Rc=0:=by
  have h:=K9 η U x y z eq 15
  rw[ite_eq_left (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at h
  norm_num only[Nat.reduceSub] at h
  rw[h9,h8,h7,high 15 (by decide)] at h
  rw[Rc,Kj η x y z _ _ _ _ rfl rfl]
  exact h.symm
 have N4:val η (coords x y z) TZ=0:=by
  have h:=K9 η U x y z eq 16
  rw[ite_eq_left (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at h
  norm_num only[Nat.reduceSub] at h
  rw[TD,h9,h8,high 16 (by decide)] at h
  rw[TZ,Kj η x y z _ _ _ _ rfl rfl]
  exact h.symm
 have N5:val η (coords x y z) OO=0:=by
  have h:=K9 η U x y z eq 17
  rw[ite_eq_left (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at h
  norm_num only[Nat.reduceSub] at h
  rw[Qr,TD,h9,high 17 (by decide)] at h
  rw[OO,Kj η x y z _ _ _ _ rfl rfl]
  exact h.symm
 have N0:∀p∈[Qf,Rc,TZ,OO,e0,e1,e2,e3],val η (coords x y z) p=0:=by
  simp only[List.mem_cons,List.not_mem_nil,or_false]
  rintro p (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  .exact N1
  .exact N2
  .exact N4
  .exact N5
  .exact he0
  .exact he1
  .exact he2
  .exact he3
 have Zk:atU U 12=val η (coords x y z) ZO:=by
  have h:=K9 η U x y z eq 12
  rw[ite_eq_left (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at h
  norm_num only[Nat.reduceSub] at h
  rw[h6,h5,h4] at h
  rw[ZO,Kj η x y z _ _ _ _ rfl rfl]
  exact h
 have UJ:atU U 12=val η (AAq x y z) u12:=by
  have h:=L5 η _ _ N0 [0,0,0,0,(HE 13655157781928194160),(HE 14656641305371851495),(HE 469314416085789630),(HE 7805619732006998022)]
  rw[show mix [0,0,0,0,(HE 13655157781928194160),(HE 14656641305371851495),(HE 469314416085789630),(HE 7805619732006998022)] [Qf,Rc,TZ,OO,e0,e1,e2,e3]=A73.plus ZO (pad u12) by decide+kernel,Br5,Mx η _ _ _ _ rfl] at h
  exact Zk.trans (Mr _ _ h)
 have Zn:atU U 13=val η (coords x y z) Mv:=by
  have h:=K9 η U x y z eq 13
  rw[ite_eq_left (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at h
  norm_num only[Nat.reduceSub] at h
  rw[h7,h6,h5] at h
  rw[Mv,Kj η x y z _ _ _ _ rfl rfl]
  exact h
 have yR:atU U 13=val η (AAq x y z) u13:=by
  have h:=L5 η _ _ N0 [(HE 489185400260644022),(HE 15959692700808773647),(HE 7059539840440564991),(HE 3425775241016855487),(HE 12148456916890081683),(HE 13175078209563284669),(HE 18297891247119922794),(HE 10973673401772121648)]
  rw[show mix [(HE 489185400260644022),(HE 15959692700808773647),(HE 7059539840440564991),(HE 3425775241016855487),(HE 12148456916890081683),(HE 13175078209563284669),(HE 18297891247119922794),(HE 10973673401772121648)] [Qf,Rc,TZ,OO,e0,e1,e2,e3]=A73.plus Mv (pad u13) by decide+kernel,Br5,Mx η _ _ _ _ rfl] at h
  exact Zn.trans (Mr _ _ h)
 have Zo:val η (coords x y z) W8=0:=by
  have h:=K9 η U x y z eq 18
  rw[ite_eq_left (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at h
  norm_num only[Nat.reduceSub] at h
  rw[UJ,Qr,TD,high 18 (by decide)] at h
  rw[W8,Kj η x y z _ _ _ _ rfl rfl]
  exact h.symm
 have Zp:val η (coords x y z) MQ=0:=by
  have h:=K9 η U x y z eq 19
  rw[ite_eq_left (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at h
  norm_num only[Nat.reduceSub] at h
  rw[yR,UJ,Qr,high 19 (by decide)] at h
  rw[MQ,Kj η x y z _ _ _ _ rfl rfl]
  exact h.symm
 have Zq:val η (coords x y z) Ko=0:=by
  have h:=K9 η U x y z eq 20
  rw[ite_eq_left (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at h
  norm_num only[Nat.reduceSub] at h
  rw[high 14 (by decide),yR,UJ,high 20 (by decide)] at h
  rw[Ko,Kj η x y z _ _ _ _ rfl rfl,zero]
  exact h.symm
 have Zz:val η (coords x y z) Om=0:=by
  have h:=K9 η U x y z eq 21
  rw[ite_eq_left (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at h
  norm_num only[Nat.reduceSub] at h
  rw[high 15 (by decide),high 14 (by decide),yR,high 21 (by decide)] at h
  rw[Om,Kj η x y z _ _ _ _ rfl rfl,zero]
  exact h.symm
 have L7:∀p∈[Qf,Rc,TZ,OO,W8,MQ,Ko,Om,e0,e1,e2,e3],val η (coords x y z) p=0:=by
  simp only[List.mem_cons,List.not_mem_nil,or_false]
  rintro p (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  .exact N1
  .exact N2
  .exact N4
  .exact N5
  .exact Zo
  .exact Zp
  .exact Zq
  .exact Zz
  .exact he0
  .exact he1
  .exact he2
  .exact he3
 have LI:vp (vp (AAq x y z) 6) 1=vp (AAq x y z) 7:=by
  simp only[vp,List.map_map,Function.comp_def,<-pow_mul]
  rfl
 have LL:vp (vp (AAq x y z) 6) 2=vp (AAq x y z) 8:=by
  simp only[vp,List.map_map,Function.comp_def,<-pow_mul]
  rfl
 refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
 .have h:=L5 η _ _ L7 [(HE 9203019234380341763),(HE 17189283933030997047),(HE 7970504162176621278),(HE 8322059496582101536),(HE 10490167217970039698),(HE 12290259152000356495),(HE 9878720497959751131),(HE 12108281336936041205),0,0,0,0]
  rw[show mix [(HE 9203019234380341763),(HE 17189283933030997047),(HE 7970504162176621278),(HE 8322059496582101536),(HE 10490167217970039698),(HE 12290259152000356495),(HE 9878720497959751131),(HE 12108281336936041205),0,0,0,0] [Qf,Rc,TZ,OO,W8,MQ,Ko,Om,e0,e1,e2,e3]=K5++a0++b0++c0 by decide+kernel,four η _ _ _ _ _ _ _ rfl rfl rfl,zero,zero_add] at h
  unfold AJK
  rw[LI,LL]
  exact h
 .have h:=L5 η _ _ L7 [(HE 3811705789630936957),(HE 7433297637669522049),(HE 8043096713452785647),(HE 14589865613982706135),(HE 18160184328066100480),(HE 12161702707206166361),(HE 772881576784857557),(HE 4983423427871500124),0,0,0,0]
  rw[show mix [(HE 3811705789630936957),(HE 7433297637669522049),(HE 8043096713452785647),(HE 14589865613982706135),(HE 18160184328066100480),(HE 12161702707206166361),(HE 772881576784857557),(HE 4983423427871500124),0,0,0,0] [Qf,Rc,TZ,OO,W8,MQ,Ko,Om,e0,e1,e2,e3]=K5++a1++b1++c1 by decide+kernel,four η _ _ _ _ _ _ _ rfl rfl rfl,zero,zero_add] at h
  unfold AJK
  rw[LI,LL]
  exact h
 .have h:=L5 η _ _ L7 [(HE 3357218893265176263),(HE 12404409442958824210),(HE 18326473564527696415),(HE 2540127231720399142),(HE 14331920902396366241),(HE 2607160891404923714),(HE 11523049362081832209),(HE 6513352035092089714),0,0,0,0]
  rw[show mix [(HE 3357218893265176263),(HE 12404409442958824210),(HE 18326473564527696415),(HE 2540127231720399142),(HE 14331920902396366241),(HE 2607160891404923714),(HE 11523049362081832209),(HE 6513352035092089714),0,0,0,0] [Qf,Rc,TZ,OO,W8,MQ,Ko,Om,e0,e1,e2,e3]=K5++a2++b2++c2 by decide+kernel,four η _ _ _ _ _ _ _ rfl rfl rfl,zero,zero_add] at h
  unfold AJK
  rw[LI,LL]
  exact h
 .have h:=L5 η _ _ L7 [(HE 291067680537300677),(HE 17552357377416554449),(HE 13940722854122910727),(HE 1733409572580627482),(HE 258721519268703907),(HE 18441251521884382206),(HE 7796762171719596579),(HE 16502016586730982524),0,0,0,0]
  rw[show mix [(HE 291067680537300677),(HE 17552357377416554449),(HE 13940722854122910727),(HE 1733409572580627482),(HE 258721519268703907),(HE 18441251521884382206),(HE 7796762171719596579),(HE 16502016586730982524),0,0,0,0] [Qf,Rc,TZ,OO,W8,MQ,Ko,Om,e0,e1,e2,e3]=K5++a3++b3++c3 by decide+kernel,four η _ _ _ _ _ _ _ rfl rfl rfl,zero,zero_add] at h
  unfold AJK
  rw[LI,LL]
  exact h
 .have h:=L5 η _ _ L7 [(HE 2750943484666710780),(HE 6972580555305157872),(HE 4456989867310308657),(HE 9589784518913727946),(HE 10540234511315504357),(HE 4629384645462654537),(HE 10923829607895256289),(HE 8816086746573381875),0,0,0,0]
  rw[show mix [(HE 2750943484666710780),(HE 6972580555305157872),(HE 4456989867310308657),(HE 9589784518913727946),(HE 10540234511315504357),(HE 4629384645462654537),(HE 10923829607895256289),(HE 8816086746573381875),0,0,0,0] [Qf,Rc,TZ,OO,W8,MQ,Ko,Om,e0,e1,e2,e3]=K5++a4++b4++c4 by decide+kernel,four η _ _ _ _ _ _ _ rfl rfl rfl,zero,zero_add] at h
  unfold AJK
  rw[LI,LL]
  exact h
 .have h:=L5 η _ _ L7 [(HE 254202989735271968),(HE 765616643564694391),(HE 16921763092461284770),(HE 15134132629928111011),(HE 3842763790502685126),(HE 4805019799766646251),(HE 15597286617123834433),(HE 17282441651706975579),0,0,0,0]
  rw[show mix [(HE 254202989735271968),(HE 765616643564694391),(HE 16921763092461284770),(HE 15134132629928111011),(HE 3842763790502685126),(HE 4805019799766646251),(HE 15597286617123834433),(HE 17282441651706975579),0,0,0,0] [Qf,Rc,TZ,OO,W8,MQ,Ko,Om,e0,e1,e2,e3]=K5++a5++b5++c5 by decide+kernel,four η _ _ _ _ _ _ _ rfl rfl rfl,zero,zero_add] at h
  unfold AJK
  rw[LI,LL]
  exact h
 .have h:=L5 η _ _ L7 [(HE 8286222226317028651),(HE 16240049712818961389),(HE 12642631031528236651),(HE 8875146020710794135),(HE 6355875309217628139),(HE 17633200510863453667),(HE 15234554746456419484),(HE 13506987681420939387),0,0,0,0]
  rw[show mix [(HE 8286222226317028651),(HE 16240049712818961389),(HE 12642631031528236651),(HE 8875146020710794135),(HE 6355875309217628139),(HE 17633200510863453667),(HE 15234554746456419484),(HE 13506987681420939387),0,0,0,0] [Qf,Rc,TZ,OO,W8,MQ,Ko,Om,e0,e1,e2,e3]=K5++a6++b6++c6 by decide+kernel,four η _ _ _ _ _ _ _ rfl rfl rfl,zero,zero_add] at h
  unfold AJK
  rw[LI,LL]
  exact h
private abbrev K2:=V × V × V
private def see (v:List F) (q:F) (r:K2):F:=
 val η v r.1+val η (vp v 1) r.2.1+q*val η (vp v 2) r.2.2
private def shift (r:K2) (j:ℕ):K2:=(times r.1 j,times r.2.1 j,times r.2.2 j)
private theorem iter (v:List F) (j k:ℕ):vp (vp v j) k=vp v (j+k):=by
 simp only [vp,List.map_map,Function.comp_def,<-pow_mul,pow_add]
private theorem Z5 (v:List F) (q:F) (r:K2) (j:ℕ):
 see η (vp v j) (q^(2^j)) (shift r j)=(see η v q r)^(2^j):=by
 unfold see shift
 dsimp only
 rw[iter,iter,Nat.add_comm j 1,Nat.add_comm j 2,<-iter,<-iter]
 unfold vp times
 rw[AJp,AJp,AJp,add_pow_char_pow _ _ 2 j,add_pow_char_pow _ _ 2 j,mul_pow]
private def K3 (rows:List K2) (w:V):K2:=
 (mix w (rows.map Prod.fst),mix w (rows.map (fun r=>r.2.1)),mix w (rows.map (fun r=>r.2.2)))
private theorem Zh (v:List F) (q:F) (rows:List K2)
 (hs:∀r∈rows,see η v q r=0) (w:V):see η v q (K3 rows w)=0:=by
 induction rows generalizing w with
 | nil=>cases w<;>simp [see,K3,mix,val]
 | cons r rs ih=>
   cases w with
   | nil=>simp [see,K3,mix,val]
   | cons a w=>
    have hv:=hs r (by simp)
    have hi:=ih (fun t ht=>hs t (by simp [ht])) w
    simp only [see,K3,List.map_cons,mix,Br5,vsc] at hv hi ⊢
    linear_combination η a*hv+hi
private def K6 (v:List F) (q:F):List V ->F
 | []=>0
 | r::rs=>val η v r+q*K6 v q rs
private def poly (v:List F) (q b:F) (ps:List K2):F:=
 K6 η v q (ps.map Prod.fst)+K6 η (vp v 1) q (ps.map (fun r=>r.2.1))+
 b*K6 η (vp v 2) q (ps.map (fun r=>r.2.2))
private theorem ZB (v:List F) (q b:F) (rows:List K2)
 (hs:∀r∈rows,see η v b r=0) (weights:List V):
 poly η v q b (weights.map (K3 rows))=0:=by
 induction weights with
 | nil=>simp [poly,K6]
 | cons r rs ih=>
  have h:=Zh η v b rows hs r
  simp only[poly,List.map_cons,K6,see] at ih h ⊢
  linear_combination h+q*ih
private def K7:List V ->List V ->List V
 | [],w=>w
 | a::as,[]=>a::as
 | a::as,b::bs=>A73.plus a b::K7 as bs
private theorem MN (v:List F) (q:F) (p r:List V):
 K6 η v q (K7 p r)=K6 η v q p+K6 η v q r:=by
 induction p generalizing r with
 | nil=>simp [K6,K7]
 | cons a p ih=>
   cases r with
   | nil=>simp [K6,K7]
   | cons b r=>rw[K7,K6,K6,K6,Br5,ih];ring
private theorem MT (v:List F) (q:F) (p:List V) (j:ℕ):
 K6 η v q (List.replicate j []++p)=q^j*K6 η v q p:=by
 induction j with
 | zero=>simp
 | succ j ih=>rw[List.replicate_succ,List.cons_append,K6,ih,pow_succ];cases v<;>simp [val]<;>ring
private theorem K8 (v:List F) (q:F) (p:List V) (h:∀r∈p,r=K5\/r=[]):
 K6 η v q p=0:=by
 have hn:val η v K5=0:=by
  unfold K5
  cases v with
  | nil=>rfl
  | cons a v=>
   cases v with
   | nil=>simp [val]
   | cons b v=>
    cases v with
    | nil=>simp [val]
    | cons c v=>
     cases v with
     | nil=>simp [val]
     | cons d v=>cases v<;>simp [val]
 induction p with
 | nil=>rfl
 | cons a p ih=>
   rw[K6,ih (fun r hr=>h r (by simp [hr])),mul_zero,add_zero]
   rcases h a (by simp) with rfl|rfl
   .exact hn
   cases v<;>rfl
private def col (p:List K2) (i:ℕ):List V:=
 match i with
 | 0=>p.map Prod.fst
 | 1=>p.map (fun r=>r.2.1)
 | _=>p.map (fun r=>r.2.2)
private theorem transport (v:List F) (q:F) (rows:List K2) (h:∀r∈rows,see η v q r=0)
 (j:ℕ) (w:List V) (p:List K2) (hp:p=w.map (K3 (rows.map (fun r=>shift r j)))):
 K6 η (vp v j) q (col p 0)+K6 η (vp v (j+1)) q (col p 1)+
 q^(2^j)*K6 η (vp v (j+2)) q (col p 2)=0:=by
 have ht:∀t∈rows.map (fun r=>shift r j),see η (vp v j) (q^(2^j)) t=0:=by
  intro t h0
  obtain ⟨u,hu,eq⟩:=List.mem_map.mp h0
  rw[<-eq,Z5,h u hu,zero_pow (by positivity)]
 rw[hp,<-iter,<-iter]
 exact ZB η (vp v j) q _ _ ht w
private def K4:List K2:=[(a0,b0,c0),(a1,b1,c1),(a2,b2,c2),(a3,b3,c3),(a4,b4,c4),(a5,b5,c5),(a6,b6,c6)]
private def O2:List V:=[[1,0,0,0,0,(HE 11048851186164908442),(HE 2791222080495295203)],[0,0,0,0,0,(HE 11621702788937799956),(HE 6148312771681333096)],[0,0,0,0,0,(HE 5877895936774104504),(HE 5168367512415977010)],[0,0,0,0,0,(HE 2446894565759749191),(HE 11784428237276616730)]]
private def PR:List K2:=[([1,0,0,0,0],[(HE 11048851186164908442),(HE 2791222080495295203),(HE 4885183075949132728),(HE 4564476014129899923),(HE 14358783717391360784)],[(HE 11658832714035816986),(HE 8579455603071297223),(HE 16164386995066269170),(HE 10992200769442771415),(HE 18112389598511054118)]),([0,0,0,0,0],[(HE 11621702788937799956),(HE 6148312771681333096),(HE 7597783204855349250),(HE 122232203474808170),(HE 1866229940603064664)],[(HE 7466835570384295836),(HE 3490100053217253137),(HE 18141817188485132000),(HE 13528956662764340196),(HE 1077697433992173984)]),([0,0,0,0,0],[(HE 5877895936774104504),(HE 5168367512415977010),(HE 14747334386447428934),(HE 1049408840485991818),(HE 4600213294346449373)],[(HE 16881356886193869778),(HE 2753139961112957225),(HE 16413780288051094487),(HE 16686622991805789875),(HE 2661809855526783771)]),([0,0,0,0,0],[(HE 2446894565759749191),(HE 11784428237276616730),(HE 5103029991960294852),(HE 5249600177558768284),(HE 2724593151599307076)],[(HE 5610281802377187591),(HE 2407399582772897678),(HE 15696722346669137687),(HE 5517092200303867806),(HE 1439905899576123944)])]
private theorem j6:PR=O2.map (K3 (K4.map (fun r=>shift r 0))):=by decide+kernel
private def On:List V:=[[0,0,0,0,0,(HE 11204487607411622893),(HE 5253255824114344074)],[0,0,0,0,0,(HE 759026626314223224),(HE 5403709751965947958)],[0,0,0,0,0,(HE 2333509563516946051),(HE 6162710827319263121)],[0,0,0,0,0,(HE 18320505315242638667),(HE 17154995387702609900)]]
private def Pe:List K2:=[([0,0,0,0,0],[(HE 11204487607411622893),(HE 5253255824114344074),(HE 7690130007236119092),(HE 7099150351816383910),(HE 10884685064307847988)],[(HE 14515785457802920255),(HE 13008940232742274896),(HE 12844307609787278993),(HE 11390914425971805509),(HE 17880391844262913675)]),([0,0,0,0,0],[(HE 759026626314223224),(HE 5403709751965947958),(HE 7255011027393798779),(HE 2975891384124902236),(HE 12452167301956188043)],[(HE 6539856084838846954),(HE 7163464178486790743),(HE 10517818330785667256),(HE 12827954175750967518),(HE 7919436114478725677)]),([0,0,0,0,0],[(HE 2333509563516946051),(HE 6162710827319263121),(HE 5986009699501068413),(HE 17392627873586385053),(HE 2418559442400197902)],[(HE 3331404807712095072),(HE 1982551789629693610),(HE 16274402481658727082),(HE 7715536270305586133),(HE 6248492734855705844)]),([0,0,0,0,0],[(HE 18320505315242638667),(HE 17154995387702609900),(HE 9733502084578158752),(HE 11316700898513256866),(HE 11531821363963005022)],[(HE 18037037886856646437),(HE 632096892728506079),(HE 5140228922823892580),(HE 7277471449605711033),(HE 4552814830395400263)])]
private theorem j7:Pe=On.map (K3 (K4.map (fun r=>shift r 0))):=by decide+kernel
private def P5:List V:=[[0,0,0,0,0,(HE 7372914239788177410),(HE 17288032474494450476)],[0,0,0,0,0,(HE 3953502101809453670),(HE 18263115103929634633)],[0,0,0,0,0,(HE 13434301915468250355),(HE 17790736364049603101)],[0,0,0,0,0,(HE 13602781474134538732),(HE 8107152718783423209)]]
private def Pn:List K2:=[([0,0,0,0,0],[(HE 7372914239788177410),(HE 17288032474494450476),(HE 7601507800716116134),(HE 851644982914970354),(HE 13380106849837902429)],[(HE 6778173730073811134),(HE 17759188574655268739),(HE 16472438166209803207),(HE 1186462665817649812),(HE 18167188735460572413)]),([0,0,0,0,0],[(HE 3953502101809453670),(HE 18263115103929634633),(HE 10572240757668503683),(HE 6478976237661428532),(HE 666013314592969858)],[(HE 542298435135887699),(HE 6425253595334119633),(HE 12415568654860249649),(HE 6542247695653805580),(HE 16854801680210330572)]),([0,0,0,0,0],[(HE 13434301915468250355),(HE 17790736364049603101),(HE 548597684276494476),(HE 9571704879382428908),(HE 16024246175976532273)],[(HE 16789523263548608092),(HE 16873432493966983078),(HE 2939094202993554036),(HE 622130845468094918),(HE 785096765057509468)]),([0,0,0,0,0],[(HE 13602781474134538732),(HE 8107152718783423209),(HE 17451591353895379294),(HE 3921324080238400877),(HE 1653740592182141168)],[(HE 12657762802572978843),(HE 10918685582702046151),(HE 123745163335009859),(HE 7533788892775079075),(HE 6440576351440925942)])]
private theorem j8:Pn=P5.map (K3 (K4.map (fun r=>shift r 0))):=by decide+kernel
private def P6:List V:=[[0,0,0,0,0,(HE 8780477891311692304),(HE 10750776228624492216)],[0,0,0,0,0,(HE 7276681007392542331),(HE 15570379377131898024)],[0,0,0,0,0,(HE 11812626639437271225),(HE 10792177204079645730)],[0,0,0,0,0,(HE 8199566714427393183),(HE 12695870021583267374)]]
private def Po:List K2:=[([0,0,0,0,0],[(HE 8780477891311692304),(HE 10750776228624492216),(HE 5773586831103996433),(HE 13285220839912134791),(HE 5708179046473669771)],[(HE 16389506797798693880),(HE 6020210058659114296),(HE 14906696067751451050),(HE 13097646882633217510),(HE 6873751657455557471)]),([0,0,0,0,0],[(HE 7276681007392542331),(HE 15570379377131898024),(HE 16176627206287908784),(HE 15448966945242412771),(HE 2279550405177161316)],[(HE 11377860225929051949),(HE 4748311257201307011),(HE 9321845295238512345),(HE 823494794579716333),(HE 1872519069869349503)]),([0,0,0,0,0],[(HE 11812626639437271225),(HE 10792177204079645730),(HE 5678549019071046047),(HE 8119257951576969402),(HE 14179193297080745839)],[(HE 4641055996164938883),(HE 3170761920920760669),(HE 1204984545855117891),(HE 10227442294381977409),(HE 10037192053695663867)]),([0,0,0,0,0],[(HE 8199566714427393183),(HE 12695870021583267374),(HE 18015000625351732358),(HE 5971785314843128650),(HE 678615069700140450)],[(HE 6710271634653774677),(HE 1301529106579327959),(HE 10513667291537284808),(HE 6244104775133859497),(HE 220549853015310018)])]
private theorem j9:Po=P6.map (K3 (K4.map (fun r=>shift r 0))):=by decide+kernel
private def P7:List V:=[[0,0,0,0,0,(HE 7966558489077320185),(HE 2394043250145797464)],[0,0,0,0,0,(HE 17702270637553873932),(HE 7211791689539687239)],[0,0,0,0,0,(HE 10439108952129160086),(HE 17194228635228681332)],[0,0,0,0,0,(HE 2066016544933332613),(HE 16351226777055081353)]]
private def Pq:List K2:=[([0,0,0,0,0],[(HE 7966558489077320185),(HE 2394043250145797464),(HE 16101364089371128449),(HE 13068980517704642126),(HE 16945582899297872439)],[(HE 7500200275631801207),(HE 4073452247738646976),(HE 3627497332148324535),(HE 4289025201026729744),(HE 11547573729245348607)]),([0,0,0,0,0],[(HE 17702270637553873932),(HE 7211791689539687239),(HE 14944912415503386913),(HE 16293309032138809362),(HE 13863957034233734610)],[(HE 15132056125389831874),(HE 17723234464046621568),(HE 16410624197498563682),(HE 490243725755229421),(HE 14683069856783530105)]),([0,0,0,0,0],[(HE 10439108952129160086),(HE 17194228635228681332),(HE 4249482639467619613),(HE 12674965816149100568),(HE 16479197815136088848)],[(HE 5974069015913075202),(HE 14670413580456331008),(HE 6919025359328458027),(HE 3772228049331458619),(HE 14894293033498738816)]),([0,0,0,0,0],[(HE 2066016544933332613),(HE 16351226777055081353),(HE 16371708257352357146),(HE 6839284237179798647),(HE 11916212607855139122)],[(HE 15615983126520268144),(HE 5770479936503297722),(HE 8484416415259363096),(HE 6140151726164733845),(HE 87658567045273888)])]
private theorem jG:Pq=P7.map (K3 (K4.map (fun r=>shift r 0))):=by decide+kernel
private def P8:List V:=[[0,0,0,0,0,(HE 9268420241657664663),(HE 3588317999385057499)],[0,0,0,0,0,(HE 12506441261242167379),(HE 7523907493558200964)],[0,0,0,0,0,(HE 3025658048848085961),(HE 526289485476417044)],[0,0,0,0,0,(HE 11516710518154867126),(HE 17264163473619075610)]]
private def Py:List K2:=[([0,0,0,0,0],[(HE 9268420241657664663),(HE 3588317999385057499),(HE 2516915195134903156),(HE 6858035253773380657),(HE 3365485881385050341)],[(HE 4386260596726745324),(HE 2163651658567031771),(HE 17793052208556614179),(HE 12251052971592640714),(HE 6343090094732070599)]),([0,0,0,0,0],[(HE 12506441261242167379),(HE 7523907493558200964),(HE 4545365039982745928),(HE 3883509081271494451),(HE 4581545795076334684)],[(HE 16608297873573007407),(HE 965450019243793),(HE 5221544516440624952),(HE 14292614749546713127),(HE 3989873899403461685)]),([0,0,0,0,0],[(HE 3025658048848085961),(HE 526289485476417044),(HE 1866144233290700627),(HE 10080058819696633695),(HE 6181909537172653241)],[(HE 639412882197368428),(HE 17869649177309766005),(HE 3323328345264045830),(HE 8971003637558978285),(HE 15779632083516336514)]),([0,0,0,0,0],[(HE 11516710518154867126),(HE 17264163473619075610),(HE 14380245117106124007),(HE 17851950925868522392),(HE 11683767601016705732)],[(HE 12678990112473522505),(HE 14525101742984298870),(HE 14648295017822488643),(HE 1540311118193766182),(HE 15808159638424935060)])]
private theorem jK:Py=P8.map (K3 (K4.map (fun r=>shift r 0))):=by decide+kernel
private def P9:List V:=[[0,0,0,0,0,(HE 11353797770803490364),(HE 115369740961777164)],[0,0,0,0,0,(HE 7611783423851837973),(HE 17515368998688679061)],[0,0,0,0,0,(HE 15998848085789568671),(HE 8083356945117213850)],[0,0,0,0,0,(HE 15679637672812628377),(HE 65716269791004397)]]
private def Q0:List K2:=[([0,0,0,0,0],[(HE 11353797770803490364),(HE 115369740961777164),(HE 2121098431360344277),(HE 301889679228018513),(HE 14409837642833425002)],[(HE 8388983745917385832),(HE 7730007674856899918),(HE 5839947876495391554),(HE 5131116528249098639),(HE 6485605505644604518)]),([0,0,0,0,0],[(HE 7611783423851837973),(HE 17515368998688679061),(HE 18357077943297748765),(HE 7650044471667325355),(HE 4414172003805472496)],[(HE 17008289582483415401),(HE 16529287601664934237),(HE 13452163535269979708),(HE 11357865888574019781),(HE 3004904413551069840)]),([0,0,0,0,0],[(HE 15998848085789568671),(HE 8083356945117213850),(HE 4946457245917199677),(HE 15021714446135808595),(HE 17562303458147856863)],[(HE 10916405151516883828),(HE 7876817620808470928),(HE 14490237234374333823),(HE 12243688102575524677),(HE 17438180393189196870)]),([0,0,0,0,0],[(HE 15679637672812628377),(HE 65716269791004397),(HE 6640879040621662438),(HE 4889876142017995525),(HE 8228763269231262404)],[(HE 505674806849716213),(HE 9393078641728044141),(HE 9429065322097308932),(HE 7258066350370665726),(HE 7213227862595040546)])]
private theorem jL:Q0=P9.map (K3 (K4.map (fun r=>shift r 0))):=by decide+kernel
private def PL:List V:=[[0,0,0,0,0,(HE 10538968444661833280),(HE 1372550649170372248)],[0,0,0,0,0,(HE 9773665762781044934),(HE 3015582972621596904)],[0,0,0,0,0,(HE 9581598485154202339),(HE 14581395122792392830)]]
private def Q1:List K2:=[([0,0,0,0,0],[(HE 10538968444661833280),(HE 1372550649170372248),(HE 3179571204796262181),(HE 8195301310018180698),(HE 16842266246586827718)],[(HE 5138639685337353191),(HE 848772014810471001),(HE 6765649007652815240),(HE 18148619302217030957),(HE 14566833957389599792)]),([0,0,0,0,0],[(HE 9773665762781044934),(HE 3015582972621596904),(HE 11447937121677843140),(HE 14852432477297854568),(HE 14753663557031440482)],[(HE 4975944590439857724),(HE 8577052061813546417),(HE 13926743969972588221),(HE 12087371695330502414),(HE 8383153791115173637)]),([0,0,0,0,0],[(HE 9581598485154202339),(HE 14581395122792392830),(HE 18171222062417434077),(HE 5304197436519144703),(HE 5171662009113129170)],[(HE 12531440502731090716),(HE 6738856997080497136),(HE 3520663010791918734),(HE 5075135661581685533),(HE 5469732936933123209)])]
private theorem jN:Q1=PL.map (K3 (K4.map (fun r=>shift r 0))):=by decide+kernel
private def Q3:List V:=O2++On++P5++P6++P7++P8++P9++PL
private def LP:List K2:=PR++Pe++Pn++Po++Pq++Py++Q0++Q1
private theorem j5:LP=Q3.map (K3 (K4.map (fun r=>shift r 0))):=by
 simp only [LP,Q3,List.map_append,j6,j7,j8,j9,jG,jK,jL,jN]
private def Q4:List V:=[[(HE 11048851186164908442),(HE 2791222080495295203),(HE 4885183075949132728),(HE 4564476014129899923),(HE 14358783717391360784),(HE 8092969123179738514),(HE 12626930312517068582)],[(HE 11621702788937799956),(HE 6148312771681333096),(HE 7597783204855349250),(HE 122232203474808170),(HE 1866229940603064664),(HE 16474536441223657185),(HE 14770933273489444896)],[(HE 5877895936774104504),(HE 5168367512415977010),(HE 14747334386447428934),(HE 1049408840485991818),(HE 4600213294346449373),(HE 288344994850113380),(HE 17345818460898325149)],[(HE 2446894565759749191),(HE 11784428237276616730),(HE 5103029991960294852),(HE 5249600177558768284),(HE 2724593151599307076),(HE 1221254431490562015),(HE 9627868082690440957)]]
private def RK:List K2:=[([(HE 11048851186164908442),(HE 2791222080495295203),(HE 4885183075949132728),(HE 4564476014129899923),(HE 14358783717391360784)],[(HE 8092969123179738514),(HE 12626930312517068582),(HE 11188309606267803439),(HE 16552565040142002040),(HE 1821898861499196597)],[(HE 16501221760559439026),(HE 2371010240256408889),(HE 15521970529663625734),(HE 9464854972921269593),(HE 1996708292232224607)]),([(HE 11621702788937799956),(HE 6148312771681333096),(HE 7597783204855349250),(HE 122232203474808170),(HE 1866229940603064664)],[(HE 16474536441223657185),(HE 14770933273489444896),(HE 3224927203586993255),(HE 7321436360448436374),(HE 46097012548888202)],[(HE 15586099383939522064),(HE 14430424044184451478),(HE 8359744344023607634),(HE 14824849892578902124),(HE 18427828099113547861)]),([(HE 5877895936774104504),(HE 5168367512415977010),(HE 14747334386447428934),(HE 1049408840485991818),(HE 4600213294346449373)],[(HE 288344994850113380),(HE 17345818460898325149),(HE 15815953027274744294),(HE 8039559153601221768),(HE 9092521385996266437)],[(HE 10330017886117466678),(HE 454948233908951185),(HE 12174949501429400515),(HE 8501041825370140812),(HE 1835307595364365069)]),([(HE 2446894565759749191),(HE 11784428237276616730),(HE 5103029991960294852),(HE 5249600177558768284),(HE 2724593151599307076)],[(HE 1221254431490562015),(HE 9627868082690440957),(HE 16805716253106632797),(HE 9023766907494517018),(HE 13668164575669674291)],[(HE 2697761276010080021),(HE 7676531180647684604),(HE 3718548932287453571),(HE 7399728564931749062),(HE 2709383019631352141)])]
private theorem jc:RK=Q4.map (K3 (K4.map (fun r=>shift r 1))):=by decide+kernel
private def Q6:List V:=[[(HE 11204487607411622893),(HE 5253255824114344074),(HE 7690130007236119092),(HE 7099150351816383910),(HE 10884685064307847988),(HE 9065713425755776592),(HE 14015815526128334445)],[(HE 759026626314223224),(HE 5403709751965947958),(HE 7255011027393798779),(HE 2975891384124902236),(HE 12452167301956188043),(HE 8205893665499622269),(HE 5588302325197349077)],[(HE 2333509563516946051),(HE 6162710827319263121),(HE 5986009699501068413),(HE 17392627873586385053),(HE 2418559442400197902),(HE 231597147908332398),(HE 1153950065170122976)],[(HE 18320505315242638667),(HE 17154995387702609900),(HE 9733502084578158752),(HE 11316700898513256866),(HE 11531821363963005022),(HE 10120569687445064796),(HE 5777637339960990561)]]
private def Rd:List K2:=[([(HE 11204487607411622893),(HE 5253255824114344074),(HE 7690130007236119092),(HE 7099150351816383910),(HE 10884685064307847988)],[(HE 9065713425755776592),(HE 14015815526128334445),(HE 4799139638885814398),(HE 4342754318010285641),(HE 15197731076799661199)],[(HE 5623684322579023897),(HE 16022916412155226540),(HE 1782743412478324367),(HE 5448691223114489983),(HE 13330024344798130527)]),([(HE 759026626314223224),(HE 5403709751965947958),(HE 7255011027393798779),(HE 2975891384124902236),(HE 12452167301956188043)],[(HE 8205893665499622269),(HE 5588302325197349077),(HE 8640005807219507406),(HE 4251822598904122019),(HE 4585377001552142685)],[(HE 8544942076188295235),(HE 17127724975456304074),(HE 11740199305874268371),(HE 11355352942662819741),(HE 8829003041221071440)]),([(HE 2333509563516946051),(HE 6162710827319263121),(HE 5986009699501068413),(HE 17392627873586385053),(HE 2418559442400197902)],[(HE 231597147908332398),(HE 1153950065170122976),(HE 10321702368688888862),(HE 16117332395059437261),(HE 4222809743706283073)],[(HE 11226713920045256838),(HE 14430376337996923552),(HE 11867946389667119257),(HE 279467497128223382),(HE 12167337213105741104)]),([(HE 18320505315242638667),(HE 17154995387702609900),(HE 9733502084578158752),(HE 11316700898513256866),(HE 11531821363963005022)],[(HE 10120569687445064796),(HE 5777637339960990561),(HE 17424997855582888361),(HE 4688252190206548418),(HE 13322946654309224362)],[(HE 4543817798039347323),(HE 12665753617951311446),(HE 14308404354610637736),(HE 16244797486690222893),(HE 5100463304142879088)])]
private theorem je:Rd=Q6.map (K3 (K4.map (fun r=>shift r 1))):=by decide+kernel
private def Q7:List V:=[[(HE 7372914239788177410),(HE 17288032474494450476),(HE 7601507800716116134),(HE 851644982914970354),(HE 13380106849837902429),(HE 9235445936854785226),(HE 17161169421566424560)],[(HE 3953502101809453670),(HE 18263115103929634633),(HE 10572240757668503683),(HE 6478976237661428532),(HE 666013314592969858),(HE 7998160891721743591),(HE 4393723949765594947)],[(HE 13434301915468250355),(HE 17790736364049603101),(HE 548597684276494476),(HE 9571704879382428908),(HE 16024246175976532273),(HE 5540837383758278428),(HE 7464344720795327464)],[(HE 13602781474134538732),(HE 8107152718783423209),(HE 17451591353895379294),(HE 3921324080238400877),(HE 1653740592182141168),(HE 8205506068801775420),(HE 11269486964673857203)]]
private def Re:List K2:=[([(HE 7372914239788177410),(HE 17288032474494450476),(HE 7601507800716116134),(HE 851644982914970354),(HE 13380106849837902429)],[(HE 9235445936854785226),(HE 17161169421566424560),(HE 14646250086545137328),(HE 4488745225888661690),(HE 4909576368246768355)],[(HE 1896594081065526359),(HE 13407378708222877516),(HE 15820365785573911926),(HE 4195524759719577760),(HE 9140530358508298306)]),([(HE 3953502101809453670),(HE 18263115103929634633),(HE 10572240757668503683),(HE 6478976237661428532),(HE 666013314592969858)],[(HE 7998160891721743591),(HE 4393723949765594947),(HE 7742742504446053198),(HE 9502246271576492492),(HE 11773457653845565281)],[(HE 1177515698839538347),(HE 2305425845934102651),(HE 12003238242742862525),(HE 8906641478619841787),(HE 8993999752464661576)]),([(HE 13434301915468250355),(HE 17790736364049603101),(HE 548597684276494476),(HE 9571704879382428908),(HE 16024246175976532273)],[(HE 5540837383758278428),(HE 7464344720795327464),(HE 6165538251882909077),(HE 12014691795547496101),(HE 5823909999759912954)],[(HE 17455323011510847648),(HE 12433952907330760800),(HE 630371733881878883),(HE 16169685368070770733),(HE 15211363325818463390)]),([(HE 13602781474134538732),(HE 8107152718783423209),(HE 17451591353895379294),(HE 3921324080238400877),(HE 1653740592182141168)],[(HE 8205506068801775420),(HE 11269486964673857203),(HE 13245830710357236890),(HE 3593809455023449361),(HE 2512662653703336169)],[(HE 13023182913265500723),(HE 6321320300413117242),(HE 11041260938960645029),(HE 12460869598740604047),(HE 17486976416521882292)])]
private theorem jg:Re=Q7.map (K3 (K4.map (fun r=>shift r 1))):=by decide+kernel
private def Q8:List V:=[[(HE 8780477891311692304),(HE 10750776228624492216),(HE 5773586831103996433),(HE 13285220839912134791),(HE 5708179046473669771),(HE 3514885685256368455),(HE 2568033079070380356)],[(HE 7276681007392542331),(HE 15570379377131898024),(HE 16176627206287908784),(HE 15448966945242412771),(HE 2279550405177161316),(HE 9309362298589599245),(HE 2975217185738660853)],[(HE 11812626639437271225),(HE 10792177204079645730),(HE 5678549019071046047),(HE 8119257951576969402),(HE 14179193297080745839),(HE 1225275694160095404),(HE 14944297155624916257)],[(HE 8199566714427393183),(HE 12695870021583267374),(HE 18015000625351732358),(HE 5971785314843128650),(HE 678615069700140450),(HE 4289738193929414981),(HE 9481177492199700725)]]
private def Rf:List K2:=[([(HE 8780477891311692304),(HE 10750776228624492216),(HE 5773586831103996433),(HE 13285220839912134791),(HE 5708179046473669771)],[(HE 3514885685256368455),(HE 2568033079070380356),(HE 8977615912526985609),(HE 6804653555707266112),(HE 3150600851277471003)],[(HE 3724264883926857742),(HE 4583025086736328740),(HE 10372779655753767485),(HE 4879160370812728463),(HE 17641234173109696493)]),([(HE 7276681007392542331),(HE 15570379377131898024),(HE 16176627206287908784),(HE 15448966945242412771),(HE 2279550405177161316)],[(HE 9309362298589599245),(HE 2975217185738660853),(HE 17231474600655862595),(HE 14226174658697856319),(HE 3501036287086966304)],[(HE 2321518642999472258),(HE 15107077952014570612),(HE 9311105982073635185),(HE 11767320395133884037),(HE 9620307129853779376)]),([(HE 11812626639437271225),(HE 10792177204079645730),(HE 5678549019071046047),(HE 8119257951576969402),(HE 14179193297080745839)],[(HE 1225275694160095404),(HE 14944297155624916257),(HE 12558385346354130315),(HE 2786971041189368574),(HE 14288760388869817173)],[(HE 12681540774954785824),(HE 6880733044760618986),(HE 18154163458086439034),(HE 8440096237343994144),(HE 9175961859092057242)]),([(HE 8199566714427393183),(HE 12695870021583267374),(HE 18015000625351732358),(HE 5971785314843128650),(HE 678615069700140450)],[(HE 4289738193929414981),(HE 9481177492199700725),(HE 2736569215357097013),(HE 3345515471666935041),(HE 7900317332874427247)],[(HE 561485483404274605),(HE 6183366503823705387),(HE 4307530670209693474),(HE 2886555397587878905),(HE 79686620678352333)])]
private theorem ji:Rf=Q8.map (K3 (K4.map (fun r=>shift r 1))):=by decide+kernel
private def Q9:List V:=[[(HE 7966558489077320185),(HE 2394043250145797464),(HE 16101364089371128449),(HE 13068980517704642126),(HE 16945582899297872439),(HE 6483477202519278953),(HE 12160139763072739172)],[(HE 17702270637553873932),(HE 7211791689539687239),(HE 14944912415503386913),(HE 16293309032138809362),(HE 13863957034233734610),(HE 12496621877540768254),(HE 18281736380472947060)],[(HE 10439108952129160086),(HE 17194228635228681332),(HE 4249482639467619613),(HE 12674965816149100568),(HE 16479197815136088848),(HE 14972037073556913005),(HE 11320933006690360134)],[(HE 2066016544933332613),(HE 16351226777055081353),(HE 16371708257352357146),(HE 6839284237179798647),(HE 11916212607855139122),(HE 18056738464442126817),(HE 7937968136846917014)]]
private def Rh:List K2:=[([(HE 7966558489077320185),(HE 2394043250145797464),(HE 16101364089371128449),(HE 13068980517704642126),(HE 16945582899297872439)],[(HE 6483477202519278953),(HE 12160139763072739172),(HE 16992882334089501738),(HE 5489207331843529670),(HE 2862439183761704191)],[(HE 14555083051671127942),(HE 1483173923819715799),(HE 3427013534792174673),(HE 11595547321255153123),(HE 1702067504335845767)]),([(HE 17702270637553873932),(HE 7211791689539687239),(HE 14944912415503386913),(HE 16293309032138809362),(HE 13863957034233734610)],[(HE 12496621877540768254),(HE 18281736380472947060),(HE 17700265732435047612),(HE 16035497519905616924),(HE 14955569726060734806)],[(HE 18336867462433354292),(HE 5175247881457238152),(HE 10375827083604224724),(HE 15032372142845287884),(HE 7353187881683326553)]),([(HE 10439108952129160086),(HE 17194228635228681332),(HE 4249482639467619613),(HE 12674965816149100568),(HE 16479197815136088848)],[(HE 14972037073556913005),(HE 11320933006690360134),(HE 9348663677992399975),(HE 1167414177268164844),(HE 10791981963658827688)],[(HE 7713017692694989427),(HE 6430916223579132700),(HE 3152247044288631867),(HE 13583335854593693120),(HE 10945213627740468095)]),([(HE 2066016544933332613),(HE 16351226777055081353),(HE 16371708257352357146),(HE 6839284237179798647),(HE 11916212607855139122)],[(HE 18056738464442126817),(HE 7937968136846917014),(HE 16207987901254087056),(HE 18236553678991552268),(HE 5417203174297567773)],[(HE 3882811862978806835),(HE 15598296236065020849),(HE 15104432273311095059),(HE 6302452545314009064),(HE 5556227642308086718)])]
private theorem jk:Rh=Q9.map (K3 (K4.map (fun r=>shift r 1))):=by decide+kernel
private def QL:List V:=[[(HE 9268420241657664663),(HE 3588317999385057499),(HE 2516915195134903156),(HE 6858035253773380657),(HE 3365485881385050341),(HE 13204288764406922696),(HE 14041631478840840005)],[(HE 12506441261242167379),(HE 7523907493558200964),(HE 4545365039982745928),(HE 3883509081271494451),(HE 4581545795076334684),(HE 14903158277947836859),(HE 2668600847374075960)],[(HE 3025658048848085961),(HE 526289485476417044),(HE 1866144233290700627),(HE 10080058819696633695),(HE 6181909537172653241),(HE 16361005729633815596),(HE 13111285843640853312)],[(HE 11516710518154867126),(HE 17264163473619075610),(HE 14380245117106124007),(HE 17851950925868522392),(HE 11683767601016705732),(HE 17320038991942124679),(HE 16017415955355311204)]]
private def Rt:List K2:=[([(HE 9268420241657664663),(HE 3588317999385057499),(HE 2516915195134903156),(HE 6858035253773380657),(HE 3365485881385050341)],[(HE 13204288764406922696),(HE 14041631478840840005),(HE 17881701505545245595),(HE 955642510263632154),(HE 10354788062639308629)],[(HE 14914618628759481521),(HE 4905337755972740341),(HE 9764172626729470934),(HE 1330231810594383109),(HE 12241365496569694002)]),([(HE 12506441261242167379),(HE 7523907493558200964),(HE 4545365039982745928),(HE 3883509081271494451),(HE 4581545795076334684)],[(HE 14903158277947836859),(HE 2668600847374075960),(HE 315877734528594710),(HE 4381234358612100210),(HE 4710527921516991156)],[(HE 185587042175542760),(HE 13922904940489287605),(HE 5230767925924308869),(HE 807549609079844229),(HE 4892327841195397390)]),([(HE 3025658048848085961),(HE 526289485476417044),(HE 1866144233290700627),(HE 10080058819696633695),(HE 6181909537172653241)],[(HE 16361005729633815596),(HE 13111285843640853312),(HE 8903480527834328647),(HE 1297322433051913686),(HE 17939946575493688865)],[(HE 11505100630798165195),(HE 7686723210910213846),(HE 16548964584049123214),(HE 5953398336736724539),(HE 16724679513798847544)]),([(HE 11516710518154867126),(HE 17264163473619075610),(HE 14380245117106124007),(HE 17851950925868522392),(HE 11683767601016705732)],[(HE 17320038991942124679),(HE 16017415955355311204),(HE 1892468879513231133),(HE 2235395422565480443),(HE 8085819668469434582)],[(HE 839873266874360510),(HE 6791045856156616751),(HE 11792812299008357048),(HE 2758448050059259590),(HE 9789253710712777506)])]
private theorem jm:Rt=QL.map (K3 (K4.map (fun r=>shift r 1))):=by decide+kernel
private def Qn:List V:=[[(HE 11353797770803490364),(HE 115369740961777164),(HE 2121098431360344277),(HE 301889679228018513),(HE 14409837642833425002),(HE 10240299963736521963),(HE 1617455307892521139)],[(HE 7611783423851837973),(HE 17515368998688679061),(HE 18357077943297748765),(HE 7650044471667325355),(HE 4414172003805472496),(HE 12443052323472620561),(HE 7072556230085993164)],[(HE 15998848085789568671),(HE 8083356945117213850),(HE 4946457245917199677),(HE 15021714446135808595),(HE 17562303458147856863),(HE 5496357658998405360),(HE 651938900494362088)],[(HE 15679637672812628377),(HE 65716269791004397),(HE 6640879040621662438),(HE 4889876142017995525),(HE 8228763269231262404),(HE 11594463636092373012),(HE 5305613410448159128)]]
private def Rv:List K2:=[([(HE 11353797770803490364),(HE 115369740961777164),(HE 2121098431360344277),(HE 301889679228018513),(HE 14409837642833425002)],[(HE 10240299963736521963),(HE 1617455307892521139),(HE 4781835243396619094),(HE 17984511201889697951),(HE 10896315096231281507)],[(HE 11661245814641101440),(HE 8760013582184870973),(HE 8301563517136109748),(HE 14648816720306161814),(HE 11868969291556090229)]),([(HE 7611783423851837973),(HE 17515368998688679061),(HE 18357077943297748765),(HE 7650044471667325355),(HE 4414172003805472496)],[(HE 12443052323472620561),(HE 7072556230085993164),(HE 2115432733707664004),(HE 16866243453963120726),(HE 10418465420352674440)],[(HE 15114735375250933941),(HE 13895293790070259603),(HE 469427486631155410),(HE 6574614811598753557),(HE 1815545731152720273)]),([(HE 15998848085789568671),(HE 8083356945117213850),(HE 4946457245917199677),(HE 15021714446135808595),(HE 17562303458147856863)],[(HE 5496357658998405360),(HE 651938900494362088),(HE 11979182383795085177),(HE 14494187928795837320),(HE 5324275895522035205)],[(HE 17906888780910603924),(HE 2809515190797898354),(HE 12249892212477436377),(HE 6465227073925546652),(HE 754826193555363591)]),([(HE 15679637672812628377),(HE 65716269791004397),(HE 6640879040621662438),(HE 4889876142017995525),(HE 8228763269231262404)],[(HE 11594463636092373012),(HE 5305613410448159128),(HE 7767319838639748870),(HE 497320736520551999),(HE 2213387602413451894)],[(HE 6914499710683071430),(HE 7474514250129149044),(HE 6963377477943659442),(HE 7221565829084836147),(HE 175588488335287372)])]
private theorem jo:Rv=Qn.map (K3 (K4.map (fun r=>shift r 1))):=by decide+kernel
private def Qv:List V:=[[(HE 10538968444661833280),(HE 1372550649170372248),(HE 3179571204796262181),(HE 8195301310018180698),(HE 16842266246586827718),(HE 14035063022104911540),(HE 2032101893929786871)],[(HE 9773665762781044934),(HE 3015582972621596904),(HE 11447937121677843140),(HE 14852432477297854568),(HE 14753663557031440482),(HE 13529764893630144239),(HE 5859058726009332045)],[(HE 9581598485154202339),(HE 14581395122792392830),(HE 18171222062417434077),(HE 5304197436519144703),(HE 5171662009113129170),(HE 5630119343016957764),(HE 12951170715553458553)],[0,0,0,0,0,(HE 10239742326604061041),(HE 11577319988724185911)]]
private def S0:List K2:=[([(HE 10538968444661833280),(HE 1372550649170372248),(HE 3179571204796262181),(HE 8195301310018180698),(HE 16842266246586827718)],[(HE 14035063022104911540),(HE 2032101893929786871),(HE 11123932435705533734),(HE 15867610850991319301),(HE 17321501708465140941)],[(HE 4672260935112419315),(HE 528272871356353953),(HE 8149106470108313271),(HE 5098576525006147768),(HE 16452897490924354039)]),([(HE 9773665762781044934),(HE 3015582972621596904),(HE 11447937121677843140),(HE 14852432477297854568),(HE 14753663557031440482)],[(HE 13529764893630144239),(HE 5859058726009332045),(HE 12199065944401543268),(HE 2387769961084695728),(HE 3422400397031009832)],[(HE 16923504832674360210),(HE 13804123776103798288),(HE 7161895768337388740),(HE 17757210128709009801),(HE 12450635259488762701)]),([(HE 9581598485154202339),(HE 14581395122792392830),(HE 18171222062417434077),(HE 5304197436519144703),(HE 5171662009113129170)],[(HE 5630119343016957764),(HE 12951170715553458553),(HE 17498746789433280863),(HE 566524896595430836),(HE 9032931078762301045)],[(HE 18346591760646108379),(HE 15073003823193093607),(HE 13016251310911171820),(HE 1426909614764370276),(HE 670294895386661556)]),([0,0,0,0,0],[(HE 10239742326604061041),(HE 11577319988724185911),(HE 6613946508477992131),(HE 2064832233541457407),(HE 103801029799291318)],[(HE 15468372396612490843),(HE 16400437535628888791),(HE 12469865862907936190),(HE 7362842003986147496),(HE 3637596494267555266)])]
private theorem jr:S0=Qv.map (K3 (K4.map (fun r=>shift r 1))):=by decide+kernel
private def S3:List V:=Q4++Q6++Q7++Q8++Q9++QL++Qn++Qv
private def Lq:List K2:=RK++Rd++Re++Rf++Rh++Rt++Rv++S0
private theorem ja:Lq=S3.map (K3 (K4.map (fun r=>shift r 1))):=by
 simp only [Lq,S3,List.map_append,jc,je,jg,ji,jk,jm,jo,jr]
private def S5:List V:=[[(HE 8092969123179738514),(HE 12626930312517068582),(HE 11188309606267803439),(HE 16552565040142002040),(HE 1821898861499196597),(HE 891852437221418140),(HE 7934734422660347339)],[(HE 5002708699653070075),(HE 13541405880659654375),(HE 14740930708194558357),(HE 18236996597370132801),(HE 18158485785883827116),(HE 13224015328185706775),(HE 9696330603716971198)],[(HE 7178719515235864824),(HE 13895832998853993868),(HE 2357955352219275014),(HE 15299504273887139692),(HE 8132339969529688677),(HE 2867006327260114594),(HE 12146805001291527320)],[(HE 18065174827415880717),(HE 11792694554372059092),(HE 788292460730506122),(HE 11144182578881363881),(HE 11051752904633395752),(HE 17348444630155770010),(HE 11586932213736800071)]]
private def Nn:List K2:=[([(HE 8092969123179738514),(HE 12626930312517068582),(HE 11188309606267803439),(HE 16552565040142002040),(HE 1821898861499196597)],[(HE 891852437221418140),(HE 7934734422660347339),(HE 2638897513810232477),(HE 4704667060573588396),(HE 10934027216125139869)],[(HE 14687354913218093013),(HE 18061929708426458800),(HE 12380816696468191438),(HE 9974754324117607999),(HE 4251179691133207711)]),([(HE 5002708699653070075),(HE 13541405880659654375),(HE 14740930708194558357),(HE 18236996597370132801),(HE 18158485785883827116)],[(HE 13224015328185706775),(HE 9696330603716971198),(HE 560171860218562428),(HE 9794574598094232770),(HE 14250234611680348457)],[(HE 8135333933033330527),(HE 17921328219450251502),(HE 6790753155743775563),(HE 11994690482267858131),(HE 12790440955260852055)]),([(HE 7178719515235864824),(HE 13895832998853993868),(HE 2357955352219275014),(HE 15299504273887139692),(HE 8132339969529688677)],[(HE 2867006327260114594),(HE 12146805001291527320),(HE 3902022912767281905),(HE 3689623514622923658),(HE 40889467344042013)],[(HE 7387966686585172984),(HE 13538256802682030550),(HE 7154671204288696231),(HE 7772019241477232608),(HE 11492659844706810638)]),([(HE 18065174827415880717),(HE 11792694554372059092),(HE 788292460730506122),(HE 11144182578881363881),(HE 11051752904633395752)],[(HE 17348444630155770010),(HE 11586932213736800071),(HE 15823984519390696657),(HE 17827704125745641401),(HE 6903284625896102251)],[(HE 7372559126693711511),(HE 7745611880333991769),(HE 4347341723356313993),(HE 14649429006847410624),(HE 12186453020238681469)])]
private theorem i2:Nn=S5.map (K3 (K4.map (fun r=>shift r 2))):=by decide+kernel
private def SE:List V:=[[(HE 3464494924570720087),(HE 16423186227392582115),(HE 11190334413196971881),(HE 8130182785890208215),(HE 13912390203474339495),(HE 14388156216465118394),(HE 15378889088672061263)],[(HE 13300076622551214658),(HE 17943653100598634373),(HE 14242442752818554463),(HE 11895460659837831142),(HE 14375878908192475094),(HE 4910957937644366970),(HE 10581847716360361503)],[(HE 6482069735183665796),(HE 8316490238250828471),(HE 2218235665690133670),(HE 7902207867284475411),(HE 6304215090741421676),(HE 7348489549727547446),(HE 2518455658483113363)],[(HE 11693872993431910204),(HE 5453079414224520651),(HE 1155258991215323907),(HE 3027285214389973527),(HE 17173217609776790366),(HE 7009555863366937709),(HE 16732490259441679895)]]
private def Nr:List K2:=[([(HE 3464494924570720087),(HE 16423186227392582115),(HE 11190334413196971881),(HE 8130182785890208215),(HE 13912390203474339495)],[(HE 14388156216465118394),(HE 15378889088672061263),(HE 3755801140989203401),(HE 1754093527109684502),(HE 12844783217654916164)],[(HE 18127346075423943149),(HE 4214064844451139197),(HE 3458420565949531446),(HE 10672174738872933553),(HE 2124398880683028321)]),([(HE 13300076622551214658),(HE 17943653100598634373),(HE 14242442752818554463),(HE 11895460659837831142),(HE 14375878908192475094)],[(HE 4910957937644366970),(HE 10581847716360361503),(HE 16704102618717892281),(HE 17918455246634500663),(HE 13007166337803693740)],[(HE 10334686382328044461),(HE 10597020192241852320),(HE 9303351817082062629),(HE 887789216938109817),(HE 7709428542308304478)]),([(HE 6482069735183665796),(HE 8316490238250828471),(HE 2218235665690133670),(HE 7902207867284475411),(HE 6304215090741421676)],[(HE 7348489549727547446),(HE 2518455658483113363),(HE 9105562086314904072),(HE 548347874369396687),(HE 17024362856517375514)],[(HE 5389476533022264115),(HE 1743169843886385091),(HE 11751123323188752644),(HE 1335010204839364228),(HE 1611513717437320679)]),([(HE 11693872993431910204),(HE 5453079414224520651),(HE 1155258991215323907),(HE 3027285214389973527),(HE 17173217609776790366)],[(HE 7009555863366937709),(HE 16732490259441679895),(HE 15030774196945038634),(HE 12397818189674044569),(HE 1171106692196145698)],[(HE 9348373307202715244),(HE 14838492024485467181),(HE 12158676696515767403),(HE 1937946892167419864),(HE 3770427412025518756)])]
private theorem i3:Nr=SE.map (K3 (K4.map (fun r=>shift r 2))):=by decide+kernel
private def SF:List V:=[[(HE 8825519531726705647),(HE 16639974254858126127),(HE 10093741191080558804),(HE 6536411608201602051),(HE 8866612702388773540),(HE 14879616634395794628),(HE 3432778832265319613)],[(HE 3526254651354768473),(HE 14595299211993368768),(HE 10370211542382082185),(HE 10640294124672662360),(HE 6880770967640695708),(HE 10893420934283762758),(HE 4892724194298400106)],[(HE 5432365568048739919),(HE 4520976188635630393),(HE 18004425623706740644),(HE 18191860879727296681),(HE 13347235094529633334),(HE 16716065914598532713),(HE 9856104735744225818)],[(HE 11015679617335109984),(HE 8525098434005874965),(HE 11464869706014043886),(HE 4142614694498964695),(HE 2899187895660124341),(HE 18251339480667393861),(HE 11438309418356464201)]]
private def Nt:List K2:=[([(HE 8825519531726705647),(HE 16639974254858126127),(HE 10093741191080558804),(HE 6536411608201602051),(HE 8866612702388773540)],[(HE 14879616634395794628),(HE 3432778832265319613),(HE 13242380965729327322),(HE 6416002603059420305),(HE 13484170768746040685)],[(HE 2443745129854460025),(HE 8947245260045080475),(HE 6399983105304259609),(HE 7553581860229966674),(HE 962542337884607488)]),([(HE 3526254651354768473),(HE 14595299211993368768),(HE 10370211542382082185),(HE 10640294124672662360),(HE 6880770967640695708)],[(HE 10893420934283762758),(HE 4892724194298400106),(HE 9943296422858817540),(HE 5665569578324765804),(HE 6110776573092685437)],[(HE 1353381479199522313),(HE 13542568993305322546),(HE 17410462666707781253),(HE 16169462169667908103),(HE 1761991782159012084)]),([(HE 5432365568048739919),(HE 4520976188635630393),(HE 18004425623706740644),(HE 18191860879727296681),(HE 13347235094529633334)],[(HE 16716065914598532713),(HE 9856104735744225818),(HE 4156524082519663881),(HE 6354352035405954166),(HE 5387105824095737290)],[(HE 12758799477628140808),(HE 3706070496573592662),(HE 10330541218232806989),(HE 65057074082562204),(HE 9854085929355864493)]),([(HE 11015679617335109984),(HE 8525098434005874965),(HE 11464869706014043886),(HE 4142614694498964695),(HE 2899187895660124341)],[(HE 18251339480667393861),(HE 11438309418356464201),(HE 18341053583481300447),(HE 3895227903946260567),(HE 14860171410411915085)],[(HE 12797907164259354239),(HE 11771584450438659034),(HE 15064954402362117704),(HE 3265588082277090355),(HE 5513244085617666527)])]
private theorem i4:Nt=SF.map (K3 (K4.map (fun r=>shift r 2))):=by decide+kernel
private def N6:List V:=[[(HE 11488130544215808988),(HE 12980934104010930819),(HE 9016566584374804426),(HE 3955173459006560483),(HE 8275549967150819821),(HE 17682803560375143749),(HE 8127423235000122615)],[(HE 7080298766661373429),(HE 8846773235762280141),(HE 2449192672339665641),(HE 8118219951145447641),(HE 8066603627037732223),(HE 5097235081402882369),(HE 10247821962000319976)],[(HE 10153165623675246465),(HE 10268678823622981794),(HE 3392758663192957778),(HE 3296893597213407763),(HE 16120452287414343978),(HE 17753525828108652477),(HE 7554803438337570502)],[(HE 8926242205510481350),(HE 12651499316048611752),(HE 3837849995569434230),(HE 11782124765621676608),(HE 16638782194532234644),(HE 9514551868403191727),(HE 1913403731583477503)]]
private def Nz:List K2:=[([(HE 11488130544215808988),(HE 12980934104010930819),(HE 9016566584374804426),(HE 3955173459006560483),(HE 8275549967150819821)],[(HE 17682803560375143749),(HE 8127423235000122615),(HE 6684792483284364171),(HE 3811612513344098023),(HE 11830743415582612714)],[(HE 13460702777371564902),(HE 11510511310917700991),(HE 17304333382209948531),(HE 5363421853741537723),(HE 909933012819955000)]),([(HE 7080298766661373429),(HE 8846773235762280141),(HE 2449192672339665641),(HE 8118219951145447641),(HE 8066603627037732223)],[(HE 5097235081402882369),(HE 10247821962000319976),(HE 8471548770099557419),(HE 2258397988800771158),(HE 11942844706147219739)],[(HE 2577393684150211965),(HE 11079566688888100234),(HE 5855636464111276591),(HE 10403498392721001283),(HE 1736211225362254296)]),([(HE 10153165623675246465),(HE 10268678823622981794),(HE 3392758663192957778),(HE 3296893597213407763),(HE 16120452287414343978)],[(HE 17753525828108652477),(HE 7554803438337570502),(HE 8554187708889199124),(HE 7155829877716856855),(HE 10104584695973019883)],[(HE 15931039199568776538),(HE 14643022753279366556),(HE 14615889579669423516),(HE 8919244490711374480),(HE 299618691801652692)]),([(HE 8926242205510481350),(HE 12651499316048611752),(HE 3837849995569434230),(HE 11782124765621676608),(HE 16638782194532234644)],[(HE 9514551868403191727),(HE 1913403731583477503),(HE 9004991565213747527),(HE 4535249036019030398),(HE 17042683400023290518)],[(HE 9239729123174047278),(HE 5720423060160561777),(HE 2101723615289414893),(HE 14560416655893924828),(HE 2245367984265839712)])]
private theorem i5:Nz=N6.map (K3 (K4.map (fun r=>shift r 2))):=by decide+kernel
private def N7:List V:=[[(HE 353071144769308220),(HE 13460849702751939763),(HE 8807585950022714082),(HE 1912359451259327855),(HE 2645549950036572733),(HE 4089253108207027506),(HE 1269580028865865920)],[(HE 14229961995320511113),(HE 14209430065729925300),(HE 14408295580150250507),(HE 16504608219180839692),(HE 8056344130959371177),(HE 17850517637841932837),(HE 9392998509716191211)],[(HE 2177631964213069231),(HE 7559744154364000454),(HE 7062523652566259717),(HE 1656989382606048257),(HE 6773532962489987025),(HE 12402130276867574997),(HE 10272204551803499730)],[(HE 12141216312405656547),(HE 11943146650979777174),(HE 9289527421279995067),(HE 14505220973726858551),(HE 9628393689737101981),(HE 10562035213570840138),(HE 15530659459162015169)]]
private def O0:List K2:=[([(HE 353071144769308220),(HE 13460849702751939763),(HE 8807585950022714082),(HE 1912359451259327855),(HE 2645549950036572733)],[(HE 4089253108207027506),(HE 1269580028865865920),(HE 1215183071429247554),(HE 15745281198950358976),(HE 7866313773104797927)],[(HE 18333123822986690829),(HE 5997189963111178305),(HE 3694143482157321926),(HE 13614395065108554942),(HE 2892392062680256975)]),([(HE 14229961995320511113),(HE 14209430065729925300),(HE 14408295580150250507),(HE 16504608219180839692),(HE 8056344130959371177)],[(HE 17850517637841932837),(HE 9392998509716191211),(HE 16782594782887353778),(HE 9987487132318296698),(HE 13459260434621290544)],[(HE 2562582428849785621),(HE 1051983160756397089),(HE 15230736875557691825),(HE 2482478803049001234),(HE 9391770794593131877)]),([(HE 2177631964213069231),(HE 7559744154364000454),(HE 7062523652566259717),(HE 1656989382606048257),(HE 6773532962489987025)],[(HE 12402130276867574997),(HE 10272204551803499730),(HE 7424244457367655707),(HE 4179089978748399824),(HE 6574177261068616447)],[(HE 3945862262264039772),(HE 5248329962702789372),(HE 2041192325689853343),(HE 5579112134718081573),(HE 9078223867856727764)]),([(HE 12141216312405656547),(HE 11943146650979777174),(HE 9289527421279995067),(HE 14505220973726858551),(HE 9628393689737101981)],[(HE 10562035213570840138),(HE 15530659459162015169),(HE 15067612548712942977),(HE 1894630999207319422),(HE 7418924106422722167)],[(HE 973021377697843649),(HE 15236416118291898542),(HE 14160003536144186662),(HE 10926900161186805267),(HE 1779549728248785985)])]
private theorem i6:O0=N7.map (K3 (K4.map (fun r=>shift r 2))):=by decide+kernel
private def N8:List V:=[[(HE 8036694729105864888),(HE 10577048434216040959),(HE 10202380496672953475),(HE 6374050026289245839),(HE 10269603397301888629),(HE 11866297079886611072),(HE 8719282481795803324)],[(HE 17441746172001648983),(HE 4255360605425980387),(HE 17478372943547797813),(HE 10865284481888709816),(HE 1826217321461030003),(HE 3872051685977411243),(HE 4775203301904516362)],[(HE 392234199949876227),(HE 13112172110826972241),(HE 3745063377403715967),(HE 15301140824239767025),(HE 14963666541663660564),(HE 15011849760366039526),(HE 4428964454431489059)],[(HE 17907021382723488491),(HE 3005297113736609041),(HE 3773369901829136411),(HE 7168270507576135958),(HE 12306677395576185172),(HE 3644483802813812608),(HE 5185397006663111334)]]
private def T8:List K2:=[([(HE 8036694729105864888),(HE 10577048434216040959),(HE 10202380496672953475),(HE 6374050026289245839),(HE 10269603397301888629)],[(HE 11866297079886611072),(HE 8719282481795803324),(HE 14209126735585893784),(HE 14557984896066041398),(HE 15156757631080042171)],[(HE 8622324997303161110),(HE 17628506713598294353),(HE 11676675411801517373),(HE 10670705840808247182),(HE 14938558766114924687)]),([(HE 17441746172001648983),(HE 4255360605425980387),(HE 17478372943547797813),(HE 10865284481888709816),(HE 1826217321461030003)],[(HE 3872051685977411243),(HE 4775203301904516362),(HE 7828401286336948354),(HE 5897449305480435924),(HE 231483532852314393)],[(HE 10679775380986999432),(HE 17982039779150744109),(HE 12834897677804518375),(HE 12159147326003957242),(HE 13332621616329317107)]),([(HE 392234199949876227),(HE 13112172110826972241),(HE 3745063377403715967),(HE 15301140824239767025),(HE 14963666541663660564)],[(HE 15011849760366039526),(HE 4428964454431489059),(HE 7992149284530749036),(HE 12255624854921514641),(HE 11745790328717881900)],[(HE 5546406390168360825),(HE 12646390039637256704),(HE 7825275381964676421),(HE 11293518226488792067),(HE 4012244689852210254)]),([(HE 17907021382723488491),(HE 3005297113736609041),(HE 3773369901829136411),(HE 7168270507576135958),(HE 12306677395576185172)],[(HE 3644483802813812608),(HE 5185397006663111334),(HE 5199541850003061400),(HE 17542875348704613076),(HE 11399498248358745340)],[(HE 5769828630481415370),(HE 1438436772954178417),(HE 9473518365774997924),(HE 10601950876403879864),(HE 34456835468255118)])]
private theorem i7:T8=N8.map (K3 (K4.map (fun r=>shift r 2))):=by decide+kernel
private def N9:List V:=[[(HE 2443212534662651298),(HE 16132417351424178629),(HE 9877888652908319509),(HE 17074722251316490169),(HE 5500761801549928951),(HE 8867034403004654725),(HE 3554512109573184454)],[(HE 15619946323514572921),(HE 675616279476037506),(HE 5498947346113561030),(HE 12476532568664498649),(HE 14597482241061582574),(HE 17082495464219547755),(HE 12635107312375900886)],[(HE 11551567471336905113),(HE 17037105874406499509),(HE 2058485460250130757),(HE 6105348349422627661),(HE 6940099884065426581),(HE 11260468014940347353),(HE 5799844375631096399)],[(HE 4006254899528479584),(HE 2661979969975754760),(HE 11735458965535990393),(HE 12613606081240692090),(HE 17057195439991963184),(HE 2602799506073842463),(HE 1488194586216304258)]]
private def T9:List K2:=[([(HE 2443212534662651298),(HE 16132417351424178629),(HE 9877888652908319509),(HE 17074722251316490169),(HE 5500761801549928951)],[(HE 8867034403004654725),(HE 3554512109573184454),(HE 16660031750063716256),(HE 8521385212366473738),(HE 12969865763114325147)],[(HE 14633646458930295713),(HE 2707899637449286848),(HE 972553411236702457),(HE 16311277650927419576),(HE 12266010405042258047)]),([(HE 15619946323514572921),(HE 675616279476037506),(HE 5498947346113561030),(HE 12476532568664498649),(HE 14597482241061582574)],[(HE 17082495464219547755),(HE 12635107312375900886),(HE 7172995780350483812),(HE 4886770814227569711),(HE 9696815928747946641)],[(HE 12245083704120840031),(HE 5615244870154212808),(HE 10903296228229503645),(HE 15447211663444199597),(HE 6694857385405759097)]),([(HE 11551567471336905113),(HE 17037105874406499509),(HE 2058485460250130757),(HE 6105348349422627661),(HE 6940099884065426581)],[(HE 11260468014940347353),(HE 5799844375631096399),(HE 2497666063428499103),(HE 10235843694146617313),(HE 12630984959215174118)],[(HE 1826973818465973562),(HE 7450133232113767205),(HE 7352573714027255434),(HE 10627792065353862292),(HE 13733514230386011959)]),([(HE 4006254899528479584),(HE 2661979969975754760),(HE 11735458965535990393),(HE 12613606081240692090),(HE 17057195439991963184)],[(HE 2602799506073842463),(HE 1488194586216304258),(HE 104960645447071483),(HE 10625943949760300244),(HE 8045972877482192436)],[(HE 17849728411242358423),(HE 4440441097928965040),(HE 15771186825205420101),(HE 2101964927917465418),(HE 12959577207386296664)])]
private theorem i8:T9=N9.map (K3 (K4.map (fun r=>shift r 2))):=by decide+kernel
private def NL:List V:=[[(HE 14249965347559743809),(HE 11414815971749618074),(HE 1781984469574279202),(HE 13298222721272356347),(HE 10698545563748499951),(HE 10733842520713000944),(HE 14172472624764750673)],[(HE 18200027880143066376),(HE 6523744954997701396),(HE 17631487241433924076),(HE 15780552868122896797),(HE 16526246118778890776),(HE 8868683350194623623),(HE 17443598660231864776)],[(HE 805063014022998392),(HE 14176208260858442952),(HE 3719325287250003938),(HE 11556883052411316922),(HE 652347946126612848),(HE 3995599022942149340),(HE 9584299711498164921)],[(HE 2590205144175932013),(HE 18244044212587479239),(HE 7715401822161600589),(HE 6541831433369781986),(HE 5375225774131809599),(HE 16518687281544157072),(HE 9278291009689172010)]]
private def TH:List K2:=[([(HE 14249965347559743809),(HE 11414815971749618074),(HE 1781984469574279202),(HE 13298222721272356347),(HE 10698545563748499951)],[(HE 10733842520713000944),(HE 14172472624764750673),(HE 11208389135468649845),(HE 7661076807882760095),(HE 12211873154226844990)],[(HE 17161125015350135967),(HE 17461402867932978263),(HE 7196309643280804489),(HE 13987714274237232729),(HE 16085888217299603156)]),([(HE 18200027880143066376),(HE 6523744954997701396),(HE 17631487241433924076),(HE 15780552868122896797),(HE 16526246118778890776)],[(HE 8868683350194623623),(HE 17443598660231864776),(HE 14964240571975957567),(HE 2593078630182922497),(HE 10170507967311206929)],[(HE 1902322619240552500),(HE 16887676228289023498),(HE 9726721274574955038),(HE 1975822618733291),(HE 11550397199389779217)]),([(HE 805063014022998392),(HE 14176208260858442952),(HE 3719325287250003938),(HE 11556883052411316922),(HE 652347946126612848)],[(HE 3995599022942149340),(HE 9584299711498164921),(HE 10981582976911483686),(HE 18128485031961769112),(HE 15188301079861970224)],[(HE 2513831062397108149),(HE 15354200972041261557),(HE 17127205334521803356),(HE 5882690030485036813),(HE 1180226444077417338)]),([(HE 2590205144175932013),(HE 18244044212587479239),(HE 7715401822161600589),(HE 6541831433369781986),(HE 5375225774131809599)],[(HE 16518687281544157072),(HE 9278291009689172010),(HE 4632989810955836603),(HE 12369571686530499059),(HE 3782318637027380274)],[(HE 7397436100518032755),(HE 12203588713587182723),(HE 7451403688483880443),(HE 10337392404074611095),(HE 1915026895112732180)])]
private theorem i9:TH=NL.map (K3 (K4.map (fun r=>shift r 2))):=by decide+kernel
private def TR:List V:=S5++SE++SF++N6++N7++N8++N9++NL
private def Ls:List K2:=Nn++Nr++Nt++Nz++O0++T8++T9++TH
private theorem ft:Ls=TR.map (K3 (K4.map (fun r=>shift r 2))):=by
 simp only [Ls,TR,List.map_append,i2,i3,i4,i5,i6,i7,i8,i9]
private def TT:List V:=[[(HE 891852437221418140),(HE 7934734422660347339),(HE 2638897513810232477),(HE 4704667060573588396),(HE 10934027216125139869),0,0],[(HE 13224015328185706775),(HE 9696330603716971198),(HE 560171860218562428),(HE 9794574598094232770),(HE 14250234611680348457),0,0],[(HE 14035955129601339920),(HE 9832936380867578273),(HE 16235433635698925815),(HE 12713035553370070739),(HE 1955968916816439106),0,0],[(HE 2922551067836278410),(HE 7534002396084651729),(HE 12653374583694146947),(HE 4239233176015402965),(HE 11561207328408346942),0,0]]
private def U6:List K2:=[([(HE 891852437221418140),(HE 7934734422660347339),(HE 2638897513810232477),(HE 4704667060573588396),(HE 10934027216125139869)],[0,0,0,0,0],[(HE 6176413890319577924),(HE 7310255656859485664),(HE 5726079974881249279),(HE 10014802913260073898),(HE 3091897706312264270)]),([(HE 13224015328185706775),(HE 9696330603716971198),(HE 560171860218562428),(HE 9794574598094232770),(HE 14250234611680348457)],[0,0,0,0,0],[(HE 1262833281513947880),(HE 10750387756176636049),(HE 12377072284860060168),(HE 12583586316732631856),(HE 2843341088513479103)]),([(HE 14035955129601339920),(HE 9832936380867578273),(HE 16235433635698925815),(HE 12713035553370070739),(HE 1955968916816439106)],[0,0,0,0,0],[(HE 472098873798702215),(HE 17512036911539104994),(HE 15549183336070230288),(HE 12094429601269582105),(HE 5763924175091735101)]),([(HE 2922551067836278410),(HE 7534002396084651729),(HE 12653374583694146947),(HE 4239233176015402965),(HE 11561207328408346942)],[0,0,0,0,0],[(HE 17004041138915646759),(HE 2890733333737789094),(HE 11884561613120020552),(HE 5337915615619697670),(HE 6026642615828181597)])]
private theorem jt:U6=TT.map (K3 (K4.map (fun r=>shift r 3))):=by decide+kernel
private def Td:List V:=[[(HE 5257784690761123468),(HE 15221189442501365726),(HE 11306661994619195402),(HE 7903270592936394138),(HE 12338038616784410441),(HE 14687354913218093013),(HE 18061929708426458800)],[(HE 7014186750256860015),(HE 17893577579202809827),(HE 15297061457820972858),(HE 11392481914510321393),(HE 10455974456943654881),(HE 8135333933033330527),(HE 17921328219450251502)],[(HE 3166104579912747055),(HE 18207929626556937279),(HE 7413179838491567239),(HE 5476866086054395824),(HE 6106719834548135749),(HE 7387966686585172984),(HE 13538256802682030550)],[(HE 1716797663166344238),(HE 397539575890494941),(HE 8247665898981707257),(HE 3574649343837160196),(HE 7693960330623076466),(HE 7372559126693711511),(HE 7745611880333991769)]]
private def U7:List K2:=[([(HE 5257784690761123468),(HE 15221189442501365726),(HE 11306661994619195402),(HE 7903270592936394138),(HE 12338038616784410441)],[(HE 14687354913218093013),(HE 18061929708426458800),(HE 12380816696468191438),(HE 9974754324117607999),(HE 4251179691133207711)],[(HE 12984505181004324979),(HE 14338470328788737806),(HE 15188385068901379787),(HE 1216059311264085943),(HE 9580893822168868871)]),([(HE 7014186750256860015),(HE 17893577579202809827),(HE 15297061457820972858),(HE 11392481914510321393),(HE 10455974456943654881)],[(HE 8135333933033330527),(HE 17921328219450251502),(HE 6790753155743775563),(HE 11994690482267858131),(HE 12790440955260852055)],[(HE 1343557819278842253),(HE 1564578149333123155),(HE 820738010639089566),(HE 11030664681043730304),(HE 13379115438659875593)]),([(HE 3166104579912747055),(HE 18207929626556937279),(HE 7413179838491567239),(HE 5476866086054395824),(HE 6106719834548135749)],[(HE 7387966686585172984),(HE 13538256802682030550),(HE 7154671204288696231),(HE 7772019241477232608),(HE 11492659844706810638)],[(HE 11247123480295071724),(HE 14171533837888577299),(HE 11278694125094107407),(HE 3179903978199472655),(HE 1233496892473287264)]),([(HE 1716797663166344238),(HE 397539575890494941),(HE 8247665898981707257),(HE 3574649343837160196),(HE 7693960330623076466)],[(HE 7372559126693711511),(HE 7745611880333991769),(HE 4347341723356313993),(HE 14649429006847410624),(HE 12186453020238681469)],[(HE 6372219810126602835),(HE 17854476466856600423),(HE 6992814570186772559),(HE 3696073127899568602),(HE 4088200404781541596)])]
private theorem ju:U7=Td.map (K3 (K4.map (fun r=>shift r 3))):=by decide+kernel
private def Te:List V:=[[(HE 6175077935404059714),(HE 16708725135651493405),(HE 1402036819088758851),(HE 6551301955162930695),(HE 1439592111180566621),(HE 3720418502644343862),(HE 1811696484698437112)],[(HE 12115763444581547069),(HE 17015647726538771260),(HE 5722956483496356780),(HE 12668969612446723905),(HE 1298631743505309453),(HE 10258966921245659644),(HE 11020392655222712264)],[(HE 18278258377449390654),(HE 3663529793335782742),(HE 16295090518450276479),(HE 7067922462232016086),(HE 3754726495770490248),(HE 2998287377165525765),(HE 3225257154526713467)],[(HE 17086279599395489262),(HE 9314443793280025138),(HE 6349110768513607522),(HE 5590126127227946156),(HE 12891822442500061957),(HE 17222934079546993173),(HE 5566595115428060481)]]
private def UD:List K2:=[([(HE 6175077935404059714),(HE 16708725135651493405),(HE 1402036819088758851),(HE 6551301955162930695),(HE 1439592111180566621)],[(HE 3720418502644343862),(HE 1811696484698437112),(HE 17161508559047567314),(HE 15336153411902083928),(HE 1269741366140485943)],[(HE 6768386543774341412),(HE 5149592794223396271),(HE 12231373346290472311),(HE 15997785121125384903),(HE 8632873462895400540)]),([(HE 12115763444581547069),(HE 17015647726538771260),(HE 5722956483496356780),(HE 12668969612446723905),(HE 1298631743505309453)],[(HE 10258966921245659644),(HE 11020392655222712264),(HE 7625830870383990470),(HE 10000689892484771993),(HE 2017950409288124063)],[(HE 9931554244161644800),(HE 754076117634056559),(HE 16605906354152155056),(HE 11971606762136936287),(HE 14541075194427024873)]),([(HE 18278258377449390654),(HE 3663529793335782742),(HE 16295090518450276479),(HE 7067922462232016086),(HE 3754726495770490248)],[(HE 2998287377165525765),(HE 3225257154526713467),(HE 13820776355810350809),(HE 16516664495075243371),(HE 7770728748615767239)],[(HE 508016554910464453),(HE 15575306844993540448),(HE 8438744863948953880),(HE 17936999460645105030),(HE 5218126321208387914)]),([(HE 17086279599395489262),(HE 9314443793280025138),(HE 6349110768513607522),(HE 5590126127227946156),(HE 12891822442500061957)],[(HE 17222934079546993173),(HE 5566595115428060481),(HE 15534792652235184415),(HE 3789591702890735283),(HE 9304029848430169088)],[(HE 5190853059634905458),(HE 6534604182160609912),(HE 15187222822627615447),(HE 15987019836981836221),(HE 4795662122324175027)])]
private theorem jw:UD=Te.map (K3 (K4.map (fun r=>shift r 3))):=by decide+kernel
private def Tf:List V:=[[(HE 529230050925610469),(HE 15871861657141677207),(HE 6087354421461930728),(HE 15313314369954094794),(HE 8590229460199389300),(HE 7575795798927114270),(HE 2518773437452468216)],[(HE 17439810847270312818),(HE 15676542760736728786),(HE 17053597883293196174),(HE 12950830668707320025),(HE 6274562791494169519),(HE 18390609403631439155),(HE 6270982724395149573)],[(HE 14253345829175195571),(HE 6287624021213044450),(HE 17961780579670190121),(HE 2375894947711943832),(HE 8712480925721392902),(HE 8014552604115307761),(HE 371230320141256820)],[(HE 11834837928765144877),(HE 14639753048361431691),(HE 18289005459127388214),(HE 11366411963546652667),(HE 7566597252953812774),(HE 6596385244979731054),(HE 7697500666161198657)]]
private def UE:List K2:=[([(HE 529230050925610469),(HE 15871861657141677207),(HE 6087354421461930728),(HE 15313314369954094794),(HE 8590229460199389300)],[(HE 7575795798927114270),(HE 2518773437452468216),(HE 296894165698684043),(HE 2740391263199568205),(HE 17998962799829175181)],[(HE 17297074239415915081),(HE 6069108591656507132),(HE 7329356210495213582),(HE 10821626425118392494),(HE 3518205036892761890)]),([(HE 17439810847270312818),(HE 15676542760736728786),(HE 17053597883293196174),(HE 12950830668707320025),(HE 6274562791494169519)],[(HE 18390609403631439155),(HE 6270982724395149573),(HE 6596891932549481159),(HE 11638549825004559975),(HE 267646336744977698)],[(HE 11137502317472092668),(HE 5592588744787209156),(HE 5304905619478019227),(HE 16844893563128555126),(HE 11632851838289540347)]),([(HE 14253345829175195571),(HE 6287624021213044450),(HE 17961780579670190121),(HE 2375894947711943832),(HE 8712480925721392902)],[(HE 8014552604115307761),(HE 371230320141256820),(HE 4528933988902988522),(HE 3119406650358583959),(HE 13922037941904927110)],[(HE 15548296717090164983),(HE 2501132979670531395),(HE 12462249413601862218),(HE 6649027407489505010),(HE 13806547168693016607)]),([(HE 11834837928765144877),(HE 14639753048361431691),(HE 18289005459127388214),(HE 11366411963546652667),(HE 7566597252953812774)],[(HE 6596385244979731054),(HE 7697500666161198657),(HE 8635567912308278152),(HE 6811292904583358827),(HE 4467413692322217563)],[(HE 14955943237802476785),(HE 10611241276588336495),(HE 13141251541347576179),(HE 8383060495346147400),(HE 17252802984988208382)])]
private theorem jx:UE=Tf.map (K3 (K4.map (fun r=>shift r 3))):=by decide+kernel
private def To:List V:=[[(HE 10899291829767264530),(HE 5684442614867513130),(HE 16946405389082380856),(HE 12656037560757087968),(HE 1332311238450582653),(HE 15080568627759625768),(HE 12899883108816843671)],[(HE 17326204447863372168),(HE 15534350474938299072),(HE 15213350151832857232),(HE 11715468427411564931),(HE 13534438937097942525),(HE 1090701846354137338),(HE 8962746009346517701)],[(HE 7341779078105893715),(HE 11104602685867853829),(HE 5226150671722584394),(HE 11030640312775359795),(HE 5522220200325184376),(HE 12130870485122838861),(HE 9266670929363773333)],[(HE 7848156617736234110),(HE 10400448684229887305),(HE 6837799085930162005),(HE 14616047807228234418),(HE 71658752848791598),(HE 10128767238270447187),(HE 18293459094070240604)]]
private def UN:List K2:=[([(HE 10899291829767264530),(HE 5684442614867513130),(HE 16946405389082380856),(HE 12656037560757087968),(HE 1332311238450582653)],[(HE 15080568627759625768),(HE 12899883108816843671),(HE 16179598360190580288),(HE 14307276053008947796),(HE 3397159907184444570)],[(HE 9973557500414263220),(HE 8470007200757898636),(HE 13201043882989525539),(HE 6309856149305521286),(HE 7709023230204199454)]),([(HE 17326204447863372168),(HE 15534350474938299072),(HE 15213350151832857232),(HE 11715468427411564931),(HE 13534438937097942525)],[(HE 1090701846354137338),(HE 8962746009346517701),(HE 13764720529880534346),(HE 7340606471340913002),(HE 4977198529842815054)],[(HE 420738192115052193),(HE 14932979133940882685),(HE 13915755078116744011),(HE 10115901961111188736),(HE 15794717394618004936)]),([(HE 7341779078105893715),(HE 11104602685867853829),(HE 5226150671722584394),(HE 11030640312775359795),(HE 5522220200325184376)],[(HE 12130870485122838861),(HE 9266670929363773333),(HE 3649630831713835974),(HE 13564781786747493758),(HE 5991406938415157477)],[(HE 13477225563316155437),(HE 11035333180840836205),(HE 11265532466356362676),(HE 4983341907394662711),(HE 12807107186118156757)]),([(HE 7848156617736234110),(HE 10400448684229887305),(HE 6837799085930162005),(HE 14616047807228234418),(HE 71658752848791598)],[(HE 10128767238270447187),(HE 18293459094070240604),(HE 10148253817704845845),(HE 15405156076658310094),(HE 6094594121795252885)],[(HE 8236485576681437476),(HE 7781566471874684267),(HE 8955709817764388126),(HE 1257359935763584046),(HE 9130498122837533964)])]
private theorem jz:UN=To.map (K3 (K4.map (fun r=>shift r 3))):=by decide+kernel
private def Tq:List V:=[[(HE 14963116213298186483),(HE 2323339554674883488),(HE 17190224968022165923),(HE 8541615300903625718),(HE 5022264615703920068),(HE 8938825734356269158),(HE 8660819184476605864)],[(HE 26685900706843288),(HE 11113944703471279803),(HE 13635114470668005777),(HE 477731029360817980),(HE 5633381436485077671),(HE 11624684394631252559),(HE 5247306233567571772)],[(HE 2211147901177396567),(HE 8747561711573752022),(HE 16818866717908628922),(HE 13285996136065969044),(HE 784610525604492574),(HE 8125205987632743677),(HE 16105668274903853513)],[(HE 3458932584005249640),(HE 9713740326390363411),(HE 53779816776473885),(HE 17888348545380745041),(HE 15985013415154861554),(HE 11109915768924436034),(HE 6139611744138725232)]]
private def UR:List K2:=[([(HE 14963116213298186483),(HE 2323339554674883488),(HE 17190224968022165923),(HE 8541615300903625718),(HE 5022264615703920068)],[(HE 8938825734356269158),(HE 8660819184476605864),(HE 2640244832475357070),(HE 14791102392344821604),(HE 14212424282371552281)],[(HE 14124183565520695710),(HE 12400492881258682840),(HE 2033867053756498476),(HE 4865416365848500837),(HE 14371276329837674523)]),([(HE 26685900706843288),(HE 11113944703471279803),(HE 13635114470668005777),(HE 477731029360817980),(HE 5633381436485077671)],[(HE 11624684394631252559),(HE 5247306233567571772),(HE 297997445007295552),(HE 16934281631281086880),(HE 11014058326818532963)],[(HE 15970993009579550640),(HE 12966414511433821497),(HE 2865041616978264307),(HE 11528702168644407339),(HE 13553996789742524908)]),([(HE 2211147901177396567),(HE 8747561711573752022),(HE 16818866717908628922),(HE 13285996136065969044),(HE 784610525604492574)],[(HE 8125205987632743677),(HE 16105668274903853513),(HE 14289513831937705),(HE 12884417997787878342),(HE 6964985645975769087)],[(HE 7523546985559014229),(HE 14347315627445311511),(HE 17460796971083278342),(HE 4098960925941304956),(HE 5620563715489865148)]),([(HE 3458932584005249640),(HE 9713740326390363411),(HE 53779816776473885),(HE 17888348545380745041),(HE 15985013415154861554)],[(HE 11109915768924436034),(HE 6139611744138725232),(HE 17284804914492062038),(HE 1194921546452607421),(HE 13683141492475671078)],[(HE 12491749821917913999),(HE 6820292466706768714),(HE 17544309088248443212),(HE 11389429748706384045),(HE 14889680141984427986)])]
private theorem k3:UR=Tq.map (K3 (K4.map (fun r=>shift r 3))):=by decide+kernel
private def Tu:List V:=[[(HE 16475395447286546510),(HE 6627209470175001872),(HE 188562946727766062),(HE 2656194200961731633),(HE 6622480964835981475),(HE 7024450404423245410),(HE 4464651158178520926)],[(HE 16624725039272671957),(HE 17394677549098967801),(HE 13845162457190543324),(HE 7320238118892827369),(HE 92439053419108787),(HE 17819238161173558257),(HE 16648508333944329554)],[(HE 4436088200768475481),(HE 3021069051686297202),(HE 5880691779539940907),(HE 4991686764962854775),(HE 863927284097806483),(HE 6049789287784204419),(HE 4393916923239743077)],[(HE 17716408740863490986),(HE 15308052907371344145),(HE 574025237397561385),(HE 14432725015821618113),(HE 8546447304160534437),(HE 15941720270526056712),(HE 12037544865343024238)]]
private def Ua:List K2:=[([(HE 16475395447286546510),(HE 6627209470175001872),(HE 188562946727766062),(HE 2656194200961731633),(HE 6622480964835981475)],[(HE 7024450404423245410),(HE 4464651158178520926),(HE 11173772957151577422),(HE 8715332628907639579),(HE 11631237615073569767)],[(HE 13528476610073378626),(HE 15929017773199848033),(HE 13189954807352761059),(HE 9397088603797061915),(HE 135511535801063126)]),([(HE 16624725039272671957),(HE 17394677549098967801),(HE 13845162457190543324),(HE 7320238118892827369),(HE 92439053419108787)],[(HE 17819238161173558257),(HE 16648508333944329554),(HE 3137490854572418954),(HE 7443429942132342193),(HE 14647946603342457043)],[(HE 16211274870866819931),(HE 9361613430070633599),(HE 12157434440384459963),(HE 3811086875705523707),(HE 131315512235585688)]),([(HE 4436088200768475481),(HE 3021069051686297202),(HE 5880691779539940907),(HE 4991686764962854775),(HE 863927284097806483)],[(HE 6049789287784204419),(HE 4393916923239743077),(HE 6163064830074972692),(HE 2572152832524024166),(HE 14574798757662929511)],[(HE 8535259165793968518),(HE 859474535951314061),(HE 8082076849579084568),(HE 5060288882712203519),(HE 3620770781576179876)]),([(HE 17716408740863490986),(HE 15308052907371344145),(HE 574025237397561385),(HE 14432725015821618113),(HE 8546447304160534437)],[(HE 15941720270526056712),(HE 12037544865343024238),(HE 5814566753525918538),(HE 3151758924099919279),(HE 6102051829564334589)],[(HE 14545085098885718206),(HE 15156400413326178491),(HE 8228308736987110753),(HE 7171333847198359861),(HE 12608055486316451406)])]
private theorem k5:Ua=Tu.map (K3 (K4.map (fun r=>shift r 3))):=by decide+kernel
private def U1:List V:=[[(HE 7814951098053974372),(HE 16308620488179947811),(HE 3570350204760521900),(HE 3740385728786849027),(HE 11745642377100321337),(HE 4412299341110015530),(HE 6157467031334165297)],[(HE 2659050532123694913),(HE 10785790791953591740),(HE 12612695141943408525),(HE 5171346897403041842),(HE 10325407939602562653),(HE 7024090685157065088),(HE 13650144869476524728)],[(HE 8621029556546059567),(HE 9391844355529103128),(HE 16821255359748216209),(HE 13642697673503024160),(HE 3932698300711238855),(HE 5168549198836256583),(HE 14206632879571189262)],[(HE 1144608556853148674),(HE 4562434409026416186),(HE 2535392373489879167),(HE 6757584646273892474),(HE 11003688137495721855),(HE 13958459725583988115),(HE 8734382844451758316)]]
private def Ub:List K2:=[([(HE 7814951098053974372),(HE 16308620488179947811),(HE 3570350204760521900),(HE 3740385728786849027),(HE 11745642377100321337)],[(HE 4412299341110015530),(HE 6157467031334165297),(HE 7871788081627346547),(HE 11732161408123485853),(HE 13102692534170928979)],[(HE 53001809230115661),(HE 14938811961053897392),(HE 5685763305254452655),(HE 6554789445247959412),(HE 2008428213241191787)]),([(HE 2659050532123694913),(HE 10785790791953591740),(HE 12612695141943408525),(HE 5171346897403041842),(HE 10325407939602562653)],[(HE 7024090685157065088),(HE 13650144869476524728),(HE 7942970528868368035),(HE 9702419994127776918),(HE 14342322617423298524)],[(HE 11632603563191502945),(HE 14964099943291955805),(HE 2133342785829751743),(HE 12597320458931460395),(HE 14231973732700496765)]),([(HE 8621029556546059567),(HE 9391844355529103128),(HE 16821255359748216209),(HE 13642697673503024160),(HE 3932698300711238855)],[(HE 5168549198836256583),(HE 14206632879571189262),(HE 319144297907165409),(HE 1911652613769041693),(HE 5697817674273161656)],[(HE 14178688784148464391),(HE 5014362777824799465),(HE 5011415569593850042),(HE 332274735539205937),(HE 8018366332733394401)]),([(HE 1144608556853148674),(HE 4562434409026416186),(HE 2535392373489879167),(HE 6757584646273892474),(HE 11003688137495721855)],[(HE 13958459725583988115),(HE 8734382844451758316),(HE 1977656634171600644),(HE 4220774492293254970),(HE 2654068268798163077)],[(HE 15001771652174356310),(HE 7747883144695441890),(HE 9207552868839094995),(HE 5385089637620974358),(HE 16722342752344433768)])]
private theorem k6:Ub=U1.map (K3 (K4.map (fun r=>shift r 3))):=by decide+kernel
private def U4:List V:=[[(HE 18346591760646108379),(HE 15073003823193093607),(HE 13016251310911171820),(HE 1426909614764370276),(HE 670294895386661556),(HE 3880343752759824582),(HE 11510785421521444152)],[(HE 15468372396612490843),(HE 16400437535628888791),(HE 12469865862907936190),(HE 7362842003986147496),(HE 3637596494267555266),(HE 4055061301420858411),(HE 3209914118742368629)]]
private def Uc:List K2:=[([(HE 18346591760646108379),(HE 15073003823193093607),(HE 13016251310911171820),(HE 1426909614764370276),(HE 670294895386661556)],[(HE 3880343752759824582),(HE 11510785421521444152),(HE 7988212881373913631),(HE 4841469893324778194),(HE 15293695969613398380)],[(HE 11914950311276253656),(HE 10269926062854267557),(HE 3686746296942604294),(HE 16482566744527122768),(HE 2725005287225137859)]),([(HE 15468372396612490843),(HE 16400437535628888791),(HE 12469865862907936190),(HE 7362842003986147496),(HE 3637596494267555266)],[(HE 4055061301420858411),(HE 3209914118742368629),(HE 14832937668165184279),(HE 7807816499845037712),(HE 2657882758704318096)],[(HE 6624821338155170026),(HE 9638237094123993326),(HE 16824791147572369075),(HE 7522688078309742848),(HE 14168382198302413850)])]
private theorem k7:Uc=U4.map (K3 (K4.map (fun r=>shift r 3))):=by decide+kernel
private def Ud:List V:=TT++Td++Te++Tf++To++Tq++Tu++U1++U4
private def Lw:List K2:=U6++U7++UD++UE++UN++UR++Ua++Ub++Uc
private theorem j3:Lw=Ud.map (K3 (K4.map (fun r=>shift r 3))):=by
 simp only [Lw,Ud,List.map_append,jt,ju,jw,jx,jz,k3,k5,k6,k7]
private def Ue:List V:=[[],[],[],[]]
private def Up:List K2:=[([],[],[]),([],[],[]),([],[],[]),([],[],[])]
private theorem k9:Up=Ue.map (K3 (K4.map (fun r=>shift r 4))):=by decide+kernel
private def Ug:List V:=[[],[],[],[]]
private def Uq:List K2:=[([],[],[]),([],[],[]),([],[],[]),([],[],[])]
private theorem kC:Uq=Ug.map (K3 (K4.map (fun r=>shift r 4))):=by decide+kernel
private def Uh:List V:=[[(HE 14425260352979537371),(HE 2548806476663552901),(HE 13967679179564049124),(HE 4670189003612000233),(HE 928980180149808726),(HE 6176413890319577924),(HE 7310255656859485664)],[(HE 86415623083412049),(HE 855790595114285160),(HE 16773729286625120739),(HE 9699515471721683936),(HE 8573823847859634369),(HE 1262833281513947880),(HE 10750387756176636049)],[(HE 7158271641651619894),(HE 3815272328621683128),(HE 2078730877856688093),(HE 17847785578901074927),(HE 9046064311355431200),(HE 472098873798702215),(HE 17512036911539104994)],[(HE 7978180295491949689),(HE 9271905731122022764),(HE 9163391019066586484),(HE 3347210250668732779),(HE 13064293923615336100),(HE 17004041138915646759),(HE 2890733333737789094)]]
private def Ur:List K2:=[([(HE 14425260352979537371),(HE 2548806476663552901),(HE 13967679179564049124),(HE 4670189003612000233),(HE 928980180149808726)],[(HE 6176413890319577924),(HE 7310255656859485664),(HE 5726079974881249279),(HE 10014802913260073898),(HE 3091897706312264270)],[(HE 8330352630601544866),(HE 8520909824976898485),(HE 4089706092292389127),(HE 13523234412364709289),(HE 11296126437913827610)]),([(HE 86415623083412049),(HE 855790595114285160),(HE 16773729286625120739),(HE 9699515471721683936),(HE 8573823847859634369)],[(HE 1262833281513947880),(HE 10750387756176636049),(HE 12377072284860060168),(HE 12583586316732631856),(HE 2843341088513479103)],[(HE 12355480440174272782),(HE 14743926617076607931),(HE 11111305536927602438),(HE 3670232911805574578),(HE 9033535405151136470)]),([(HE 7158271641651619894),(HE 3815272328621683128),(HE 2078730877856688093),(HE 17847785578901074927),(HE 9046064311355431200)],[(HE 472098873798702215),(HE 17512036911539104994),(HE 15549183336070230288),(HE 12094429601269582105),(HE 5763924175091735101)],[(HE 11368778603182054982),(HE 18389046883295822884),(HE 13673116244027277010),(HE 13565234926582760302),(HE 229062137609304711)]),([(HE 7978180295491949689),(HE 9271905731122022764),(HE 9163391019066586484),(HE 3347210250668732779),(HE 13064293923615336100)],[(HE 17004041138915646759),(HE 2890733333737789094),(HE 11884561613120020552),(HE 5337915615619697670),(HE 6026642615828181597)],[(HE 11753075588857619089),(HE 14964317669247982019),(HE 1770148862929281681),(HE 8085837955514576971),(HE 5657268170925489686)])]
private theorem kD:Ur=Uh.map (K3 (K4.map (fun r=>shift r 4))):=by decide+kernel
private def Uj:List V:=[[(HE 5245373170791374951),(HE 6836318207511619683),(HE 6687714684125202578),(HE 5680277162025765407),(HE 17623300461935927181),(HE 12984505181004324979),(HE 14338470328788737806)],[(HE 17145411143681880890),(HE 17075361906765712695),(HE 12255066236090696770),(HE 4747101090770119776),(HE 2001010952838882774),(HE 1343557819278842253),(HE 1564578149333123155)],[(HE 16008385345222570489),(HE 3911512037151005730),(HE 12792322968433542311),(HE 3147306689691914763),(HE 5329373882970177579),(HE 11247123480295071724),(HE 14171533837888577299)],[(HE 16866083598266932241),(HE 14523569637254663579),(HE 12017516360275185088),(HE 8347177543076703576),(HE 8177845727252666244),(HE 6372219810126602835),(HE 17854476466856600423)]]
private def Us:List K2:=[([(HE 5245373170791374951),(HE 6836318207511619683),(HE 6687714684125202578),(HE 5680277162025765407),(HE 17623300461935927181)],[(HE 12984505181004324979),(HE 14338470328788737806),(HE 15188385068901379787),(HE 1216059311264085943),(HE 9580893822168868871)],[(HE 13381047962363686027),(HE 9590267645535462720),(HE 11983723300708109294),(HE 7556602494203066245),(HE 4701295953173401326)]),([(HE 17145411143681880890),(HE 17075361906765712695),(HE 12255066236090696770),(HE 4747101090770119776),(HE 2001010952838882774)],[(HE 1343557819278842253),(HE 1564578149333123155),(HE 820738010639089566),(HE 11030664681043730304),(HE 13379115438659875593)],[(HE 8812228705827901724),(HE 11820611808197983231),(HE 10818278783258702838),(HE 342385236487863428),(HE 8856914387073361068)]),([(HE 16008385345222570489),(HE 3911512037151005730),(HE 12792322968433542311),(HE 3147306689691914763),(HE 5329373882970177579)],[(HE 11247123480295071724),(HE 14171533837888577299),(HE 11278694125094107407),(HE 3179903978199472655),(HE 1233496892473287264)],[(HE 11945597099231895343),(HE 10765750240343869304),(HE 10699399573492335315),(HE 2352118099511088046),(HE 9052146067357964205)]),([(HE 16866083598266932241),(HE 14523569637254663579),(HE 12017516360275185088),(HE 8347177543076703576),(HE 8177845727252666244)],[(HE 6372219810126602835),(HE 17854476466856600423),(HE 6992814570186772559),(HE 3696073127899568602),(HE 4088200404781541596)],[(HE 12815509483799072513),(HE 1464987692800462068),(HE 6349596061157660111),(HE 4605002802127602170),(HE 17963537312904738681)])]
private theorem kI:Us=Uj.map (K3 (K4.map (fun r=>shift r 4))):=by decide+kernel
private def Uk:List V:=[[(HE 7748149176782531918),(HE 3222354507355356904),(HE 1201385207478369587),(HE 10151980002096825327),(HE 2559620939161880994),(HE 6768386543774341412),(HE 5149592794223396271)],[(HE 3235359601731224967),(HE 16546389072257171279),(HE 17169263510679658341),(HE 17708070286010546729),(HE 6704396774563637654),(HE 9931554244161644800),(HE 754076117634056559)],[(HE 8453232112862673943),(HE 5453757451101237769),(HE 17901814865905475162),(HE 14409351334143969262),(HE 6272869146806734129),(HE 508016554910464453),(HE 15575306844993540448)],[(HE 912683219422785661),(HE 12879286031813240621),(HE 10520133209393235704),(HE 2295399956063072274),(HE 5457658344409495285),(HE 5190853059634905458),(HE 6534604182160609912)]]
private def Ut:List K2:=[([(HE 7748149176782531918),(HE 3222354507355356904),(HE 1201385207478369587),(HE 10151980002096825327),(HE 2559620939161880994)],[(HE 6768386543774341412),(HE 5149592794223396271),(HE 12231373346290472311),(HE 15997785121125384903),(HE 8632873462895400540)],[(HE 4382777107350544919),(HE 9089546884152560167),(HE 10957184978016651033),(HE 11659170367329450502),(HE 5175679804946326141)]),([(HE 3235359601731224967),(HE 16546389072257171279),(HE 17169263510679658341),(HE 17708070286010546729),(HE 6704396774563637654)],[(HE 9931554244161644800),(HE 754076117634056559),(HE 16605906354152155056),(HE 11971606762136936287),(HE 14541075194427024873)],[(HE 10302182032642937975),(HE 9956086179811209079),(HE 1740431408210637048),(HE 12416558046324871436),(HE 17900006228646420668)]),([(HE 8453232112862673943),(HE 5453757451101237769),(HE 17901814865905475162),(HE 14409351334143969262),(HE 6272869146806734129)],[(HE 508016554910464453),(HE 15575306844993540448),(HE 8438744863948953880),(HE 17936999460645105030),(HE 5218126321208387914)],[(HE 14855133900773231537),(HE 6510561292222624216),(HE 7677823213183929614),(HE 18277957803975630174),(HE 17722534553999906488)]),([(HE 912683219422785661),(HE 12879286031813240621),(HE 10520133209393235704),(HE 2295399956063072274),(HE 5457658344409495285)],[(HE 5190853059634905458),(HE 6534604182160609912),(HE 15187222822627615447),(HE 15987019836981836221),(HE 4795662122324175027)],[(HE 1541735234511578791),(HE 7804303406614881767),(HE 16630893732969310327),(HE 493143505007843501),(HE 15363433905287735694)])]
private theorem kL:Ut=Uk.map (K3 (K4.map (fun r=>shift r 4))):=by decide+kernel
private def Ul:List V:=[[(HE 9394861073786698091),(HE 3101613821607439849),(HE 1720431420722041160),(HE 8193315938712738778),(HE 17086511662482269654),(HE 17297074239415915081),(HE 6069108591656507132)],[(HE 9422431992936005978),(HE 5065221558145846045),(HE 15527498262900467185),(HE 14515433916015489202),(HE 1913905005705769734),(HE 11137502317472092668),(HE 5592588744787209156)],[(HE 5044034991271710113),(HE 10905189136090297141),(HE 2044917525544203062),(HE 18420383328876796387),(HE 2113539562021462315),(HE 15548296717090164983),(HE 2501132979670531395)],[(HE 10929818819501948803),(HE 9675658214592980958),(HE 3124801381100127344),(HE 9741588486090528686),(HE 11913837116653756007),(HE 14955943237802476785),(HE 10611241276588336495)]]
private def Uv:List K2:=[([(HE 9394861073786698091),(HE 3101613821607439849),(HE 1720431420722041160),(HE 8193315938712738778),(HE 17086511662482269654)],[(HE 17297074239415915081),(HE 6069108591656507132),(HE 7329356210495213582),(HE 10821626425118392494),(HE 3518205036892761890)],[(HE 11669635472641953771),(HE 6577631452161310424),(HE 1871186604162767164),(HE 9849885730128747969),(HE 16292488774546170005)]),([(HE 9422431992936005978),(HE 5065221558145846045),(HE 15527498262900467185),(HE 14515433916015489202),(HE 1913905005705769734)],[(HE 11137502317472092668),(HE 5592588744787209156),(HE 5304905619478019227),(HE 16844893563128555126),(HE 11632851838289540347)],[(HE 8550981875573509782),(HE 2858337464081818786),(HE 1354320643661376976),(HE 9896485743924246057),(HE 12904055389388782172)]),([(HE 5044034991271710113),(HE 10905189136090297141),(HE 2044917525544203062),(HE 18420383328876796387),(HE 2113539562021462315)],[(HE 15548296717090164983),(HE 2501132979670531395),(HE 12462249413601862218),(HE 6649027407489505010),(HE 13806547168693016607)],[(HE 8674923682226779065),(HE 8867587237663779978),(HE 4426660936701666409),(HE 11270831681319588889),(HE 12952576904251514287)]),([(HE 10929818819501948803),(HE 9675658214592980958),(HE 3124801381100127344),(HE 9741588486090528686),(HE 11913837116653756007)],[(HE 14955943237802476785),(HE 10611241276588336495),(HE 13141251541347576179),(HE 8383060495346147400),(HE 17252802984988208382)],[(HE 8003591456343245359),(HE 11819681889755794265),(HE 3033324422812568055),(HE 4404224071888755760),(HE 4325139730022662365)])]
private theorem kN:Uv=Ul.map (K3 (K4.map (fun r=>shift r 4))):=by decide+kernel
private def Um:List V:=[[(HE 1644793022376234868),(HE 14506281205367383567),(HE 4114835570790066291),(HE 17070580702688771221),(HE 7942688314812580712),(HE 17952792890913949703),(HE 635007702591611636)],[(HE 7168755968977961337),(HE 2199564184031108991),(HE 11066518703239945325),(HE 14983924605454299211),(HE 8232871950504768032),(HE 17706850705063855620),(HE 11286722906627364218)],[(HE 2237691378989948922),(HE 10627180747688367205),(HE 4116128090693793617),(HE 13765460766030851429),(HE 18296521607459057193),(HE 16276266664676707348),(HE 11509538598512536050)],[(HE 10173300116809622978),(HE 13041203894134386463),(HE 15260956845282231022),(HE 13302786866334224919),(HE 6112718952643640947),(HE 4361887265967594992),(HE 5647924786033947551)]]
private def V1:List K2:=[([(HE 1644793022376234868),(HE 14506281205367383567),(HE 4114835570790066291),(HE 17070580702688771221),(HE 7942688314812580712)],[(HE 17952792890913949703),(HE 635007702591611636),(HE 6667798668123310560),(HE 18045076670056666322),(HE 8841053704874257415)],[(HE 12984317541210520268),(HE 16492192717219969199),(HE 41784799606823729),(HE 5643339134623911883),(HE 3855843212982077532)]),([(HE 7168755968977961337),(HE 2199564184031108991),(HE 11066518703239945325),(HE 14983924605454299211),(HE 8232871950504768032)],[(HE 17706850705063855620),(HE 11286722906627364218),(HE 14861526646037291471),(HE 8129412516889221593),(HE 13116899856129046691)],[(HE 77149337869478163),(HE 14479850068999981456),(HE 11571278250151246940),(HE 15083262398912999568),(HE 3114745372118265737)]),([(HE 2237691378989948922),(HE 10627180747688367205),(HE 4116128090693793617),(HE 13765460766030851429),(HE 18296521607459057193)],[(HE 16276266664676707348),(HE 11509538598512536050),(HE 13467363748445946616),(HE 8115854631201374732),(HE 820978888721989060)],[0,0,0,0,0]),([(HE 10173300116809622978),(HE 13041203894134386463),(HE 15260956845282231022),(HE 13302786866334224919),(HE 6112718952643640947)],[(HE 4361887265967594992),(HE 5647924786033947551),(HE 9058571978349287331),(HE 6443365598021601130),(HE 10699479170231762286)],[0,0,0,0,0])]
private theorem kR:V1=Um.map (K3 (K4.map (fun r=>shift r 4))):=by decide+kernel
private def Un:List V:=[[(HE 17739262438978356619),(HE 8135704329664921585),(HE 6935826694164356746),(HE 4651178544753491493),(HE 2301200914064721708),(HE 3638113894463204708),(HE 10448078249175089252)],[(HE 14453691139311980255),(HE 17330507888541874032),(HE 17972550796396569662),(HE 5835098031589880891),(HE 11232755086143930789),(HE 2956072413465528544),(HE 10277079566244065626)],[(HE 6836700761139296893),(HE 11694768401204440363),(HE 7089865217821183595),(HE 9942273969497791369),(HE 17403466493107154575),(HE 5618708609808813921),(HE 1581594651869385767)],[(HE 3891268688410301188),(HE 4947590451701603164),(HE 13955686441222586177),(HE 2862206883034484848),(HE 10884232497174669789),(HE 12949425735760371672),(HE 4124797786089278916)]]
private def V2:List K2:=[([(HE 17739262438978356619),(HE 8135704329664921585),(HE 6935826694164356746),(HE 4651178544753491493),(HE 2301200914064721708)],[(HE 3638113894463204708),(HE 10448078249175089252),(HE 13942659127925616244),(HE 11286703673862364648),(HE 17850882237302444058)],[0,0,0,0,0]),([(HE 14453691139311980255),(HE 17330507888541874032),(HE 17972550796396569662),(HE 5835098031589880891),(HE 11232755086143930789)],[(HE 2956072413465528544),(HE 10277079566244065626),(HE 9558087568854184458),(HE 3201460820544545354),(HE 1755228203976242707)],[0,0,0,0,0]),([(HE 6836700761139296893),(HE 11694768401204440363),(HE 7089865217821183595),(HE 9942273969497791369),(HE 17403466493107154575)],[(HE 5618708609808813921),(HE 1581594651869385767),(HE 11947871435144237710),(HE 14358752788886064144),(HE 18270279502196323878)],[0,0,0,0,0]),([(HE 3891268688410301188),(HE 4947590451701603164),(HE 13955686441222586177),(HE 2862206883034484848),(HE 10884232497174669789)],[(HE 12949425735760371672),(HE 4124797786089278916),(HE 1405049276842139288),(HE 10037432697038302590),(HE 16316307194258722185)],[0,0,0,0,0])]
private theorem kT:V2=Un.map (K3 (K4.map (fun r=>shift r 4))):=by decide+kernel
private def Uo:List V:=[[(HE 15848536879690685529),(HE 7921228380838953327),(HE 938358635099424918),(HE 9308380996490304651),(HE 793356390623711160),(HE 12124465519006968638),(HE 2674675983611249618)],[(HE 2458983621123998751),(HE 14327907461005029247),(HE 5414856514462107913),(HE 7808655427438531707),(HE 9559439170665948033),(HE 18415090391820626918),(HE 17709012147605205984)],[(HE 2513831062397108149),(HE 15354200972041261557),(HE 17127205334521803356),(HE 5882690030485036813),(HE 1180226444077417338),(HE 11481269752404296719),(HE 7279760377231265536)],[(HE 7397436100518032755),(HE 12203588713587182723),(HE 7451403688483880443),(HE 10337392404074611095),(HE 1915026895112732180),(HE 15040792228341745751),(HE 6792686179875988613)]]
private def V3:List K2:=[([(HE 15848536879690685529),(HE 7921228380838953327),(HE 938358635099424918),(HE 9308380996490304651),(HE 793356390623711160)],[(HE 12124465519006968638),(HE 2674675983611249618),(HE 13372014596871506507),(HE 5595922073078770623),(HE 293583822960291141)],[0,0,0,0,0]),([(HE 2458983621123998751),(HE 14327907461005029247),(HE 5414856514462107913),(HE 7808655427438531707),(HE 9559439170665948033)],[(HE 18415090391820626918),(HE 17709012147605205984),(HE 610022048410215700),(HE 6067754888361329988),(HE 14031357145924578347)],[0,0,0,0,0]),([(HE 2513831062397108149),(HE 15354200972041261557),(HE 17127205334521803356),(HE 5882690030485036813),(HE 1180226444077417338)],[(HE 11481269752404296719),(HE 7279760377231265536),(HE 915821029474935487),(HE 9279237634513852264),(HE 4299348303388486291)],[0,0,0,0,0]),([(HE 7397436100518032755),(HE 12203588713587182723),(HE 7451403688483880443),(HE 10337392404074611095),(HE 1915026895112732180)],[(HE 15040792228341745751),(HE 6792686179875988613),(HE 15513963341528411815),(HE 9765038609264533546),(HE 15426797303047923138)],[0,0,0,0,0])]
private theorem kV:V3=Uo.map (K3 (K4.map (fun r=>shift r 4))):=by decide+kernel
private def Ve:List V:=Ue++Ug++Uh++Uj++Uk++Ul++Um++Un++Uo
private def Lx:List K2:=Up++Uq++Ur++Us++Ut++Uv++V1++V2++V3
private theorem k8:Lx=Ve.map (K3 (K4.map (fun r=>shift r 4))):=by
 simp only [Lx,Ve,List.map_append,k9,kC,kD,kI,kL,kN,kR,kT,kV]
private def Vn:List V:=[[],[],[],[]]
private def SW:List K2:=[([],[],[]),([],[],[]),([],[],[]),([],[],[])]
private theorem ka:SW=Vn.map (K3 (K4.map (fun r=>shift r 5))):=by decide+kernel
private def Vq:List V:=[[],[],[],[]]
private def Sm:List K2:=[([],[],[]),([],[],[]),([],[],[]),([],[],[])]
private theorem kc:Sm=Vq.map (K3 (K4.map (fun r=>shift r 5))):=by decide+kernel
private def W1:List V:=[[],[],[],[]]
private def Sq:List K2:=[([],[],[]),([],[],[]),([],[],[]),([],[],[])]
private theorem ke:Sq=W1.map (K3 (K4.map (fun r=>shift r 5))):=by decide+kernel
private def W2:List V:=[[],[],[],[]]
private def Su:List K2:=[([],[],[]),([],[],[]),([],[],[]),([],[],[])]
private theorem kf:Su=W2.map (K3 (K4.map (fun r=>shift r 5))):=by decide+kernel
private def WC:List V:=[[],[],[],[]]
private def Sz:List K2:=[([],[],[]),([],[],[]),([],[],[]),([],[],[])]
private theorem kg:Sz=WC.map (K3 (K4.map (fun r=>shift r 5))):=by decide+kernel
private def Wd:List V:=[[],[],[],[]]
private def T2:List K2:=[([],[],[]),([],[],[]),([],[],[]),([],[],[])]
private theorem kh:T2=Wd.map (K3 (K4.map (fun r=>shift r 5))):=by decide+kernel
private def Wf:List V:=[[(HE 8308037061274400691),(HE 9032956999602601848),(HE 16986241851486835651),(HE 12537424479254601812),(HE 1173830127203659289),(HE 8330352630601544866),(HE 8520909824976898485)],[(HE 17324676852509436069),(HE 6025508199712688519),(HE 1089886766748580484),(HE 18209072130224450777),(HE 7870758490700123499),(HE 12355480440174272782),(HE 14743926617076607931)],[(HE 6550577421107836985),(HE 477233604832122271),(HE 2788460370565865292),(HE 3857664885553107771),(HE 13465569176012889105),(HE 11368778603182054982),(HE 18389046883295822884)],[(HE 5676038176032285908),(HE 2710279469901502196),(HE 143993801336294077),(HE 5195013136456078148),(HE 16918374769437497442),(HE 11753075588857619089),(HE 14964317669247982019)]]
private def T4:List K2:=[([(HE 8308037061274400691),(HE 9032956999602601848),(HE 16986241851486835651),(HE 12537424479254601812),(HE 1173830127203659289)],[(HE 8330352630601544866),(HE 8520909824976898485),(HE 4089706092292389127),(HE 13523234412364709289),(HE 11296126437913827610)],[0,0,0,0,0]),([(HE 17324676852509436069),(HE 6025508199712688519),(HE 1089886766748580484),(HE 18209072130224450777),(HE 7870758490700123499)],[(HE 12355480440174272782),(HE 14743926617076607931),(HE 11111305536927602438),(HE 3670232911805574578),(HE 9033535405151136470)],[0,0,0,0,0]),([(HE 6550577421107836985),(HE 477233604832122271),(HE 2788460370565865292),(HE 3857664885553107771),(HE 13465569176012889105)],[(HE 11368778603182054982),(HE 18389046883295822884),(HE 13673116244027277010),(HE 13565234926582760302),(HE 229062137609304711)],[0,0,0,0,0]),([(HE 5676038176032285908),(HE 2710279469901502196),(HE 143993801336294077),(HE 5195013136456078148),(HE 16918374769437497442)],[(HE 11753075588857619089),(HE 14964317669247982019),(HE 1770148862929281681),(HE 8085837955514576971),(HE 5657268170925489686)],[0,0,0,0,0])]
private theorem ki:T4=Wf.map (K3 (K4.map (fun r=>shift r 5))):=by decide+kernel
private def Wg:List V:=[[(HE 17761637627336924410),(HE 4388864887200029116),(HE 15944987695661182040),(HE 16079824675461138317),(HE 3515646094745423873),(HE 13381047962363686027),(HE 9590267645535462720)],[(HE 17627732931085446992),(HE 4426598795989261411),(HE 11774531668190311161),(HE 12939952429749776993),(HE 11836210258330742783),(HE 8812228705827901724),(HE 11820611808197983231)],[(HE 2706852118742037556),(HE 15197700927279385648),(HE 6313602002252053128),(HE 18421664949358297708),(HE 12938088029930269594),(HE 11945597099231895343),(HE 10765750240343869304)],[(HE 2228725868123602007),(HE 7464912540309335694),(HE 16142683329973252052),(HE 1532206666080253395),(HE 3228500121542615643),(HE 12815509483799072513),(HE 1464987692800462068)]]
private def T7:List K2:=[([(HE 17761637627336924410),(HE 4388864887200029116),(HE 15944987695661182040),(HE 16079824675461138317),(HE 3515646094745423873)],[(HE 13381047962363686027),(HE 9590267645535462720),(HE 11983723300708109294),(HE 7556602494203066245),(HE 4701295953173401326)],[0,0,0,0,0]),([(HE 17627732931085446992),(HE 4426598795989261411),(HE 11774531668190311161),(HE 12939952429749776993),(HE 11836210258330742783)],[(HE 8812228705827901724),(HE 11820611808197983231),(HE 10818278783258702838),(HE 342385236487863428),(HE 8856914387073361068)],[0,0,0,0,0]),([(HE 2706852118742037556),(HE 15197700927279385648),(HE 6313602002252053128),(HE 18421664949358297708),(HE 12938088029930269594)],[(HE 11945597099231895343),(HE 10765750240343869304),(HE 10699399573492335315),(HE 2352118099511088046),(HE 9052146067357964205)],[0,0,0,0,0]),([(HE 2228725868123602007),(HE 7464912540309335694),(HE 16142683329973252052),(HE 1532206666080253395),(HE 3228500121542615643)],[(HE 12815509483799072513),(HE 1464987692800462068),(HE 6349596061157660111),(HE 4605002802127602170),(HE 17963537312904738681)],[0,0,0,0,0])]
private theorem kj:T7=Wg.map (K3 (K4.map (fun r=>shift r 5))):=by decide+kernel
private def Wl:List V:=[[(HE 1440040182034945148),(HE 17875181535047397811),(HE 1053510732847173800),(HE 14970421690710010532),(HE 428523560562768787),(HE 4382777107350544919),(HE 9089546884152560167)],[(HE 2266876035756118205),(HE 8369989833291405215),(HE 11583497831038751151),(HE 6978131628128106687),(HE 14081597392788249779),(HE 10302182032642937975),(HE 9956086179811209079)],[(HE 16800395832086308233),(HE 7992641355002831757),(HE 8979307175306226087),(HE 14339382713042667415),(HE 690692689084029495),(HE 14855133900773231537),(HE 6510561292222624216)],[(HE 1828783614279362793),(HE 10093166861321854014),(HE 11924538151192212422),(HE 16429642454997762335),(HE 8713957044952937356),(HE 1541735234511578791),(HE 7804303406614881767)]]
private def X3:List K2:=[([(HE 1440040182034945148),(HE 17875181535047397811),(HE 1053510732847173800),(HE 14970421690710010532),(HE 428523560562768787)],[(HE 4382777107350544919),(HE 9089546884152560167),(HE 10957184978016651033),(HE 11659170367329450502),(HE 5175679804946326141)],[0,0,0,0,0]),([(HE 2266876035756118205),(HE 8369989833291405215),(HE 11583497831038751151),(HE 6978131628128106687),(HE 14081597392788249779)],[(HE 10302182032642937975),(HE 9956086179811209079),(HE 1740431408210637048),(HE 12416558046324871436),(HE 17900006228646420668)],[0,0,0,0,0]),([(HE 16800395832086308233),(HE 7992641355002831757),(HE 8979307175306226087),(HE 14339382713042667415),(HE 690692689084029495)],[(HE 14855133900773231537),(HE 6510561292222624216),(HE 7677823213183929614),(HE 18277957803975630174),(HE 17722534553999906488)],[0,0,0,0,0]),([(HE 1828783614279362793),(HE 10093166861321854014),(HE 11924538151192212422),(HE 16429642454997762335),(HE 8713957044952937356)],[(HE 1541735234511578791),(HE 7804303406614881767),(HE 16630893732969310327),(HE 493143505007843501),(HE 15363433905287735694)],[0,0,0,0,0])]
private theorem kk:X3=Wl.map (K3 (K4.map (fun r=>shift r 5))):=by decide+kernel
private def SS:List V:=[[(HE 53001809230115661),(HE 14938811961053897392),(HE 5685763305254452655),(HE 6554789445247959412),(HE 2008428213241191787),(HE 11669635472641953771),(HE 6577631452161310424)],[(HE 11632603563191502945),(HE 14964099943291955805),(HE 2133342785829751743),(HE 12597320458931460395),(HE 14231973732700496765),(HE 8550981875573509782),(HE 2858337464081818786)],[(HE 14178688784148464391),(HE 5014362777824799465),(HE 5011415569593850042),(HE 332274735539205937),(HE 8018366332733394401),(HE 8674923682226779065),(HE 8867587237663779978)],[(HE 15001771652174356310),(HE 7747883144695441890),(HE 9207552868839094995),(HE 5385089637620974358),(HE 16722342752344433768),(HE 8003591456343245359),(HE 11819681889755794265)]]
private def XX:List K2:=[([(HE 53001809230115661),(HE 14938811961053897392),(HE 5685763305254452655),(HE 6554789445247959412),(HE 2008428213241191787)],[(HE 11669635472641953771),(HE 6577631452161310424),(HE 1871186604162767164),(HE 9849885730128747969),(HE 16292488774546170005)],[0,0,0,0,0]),([(HE 11632603563191502945),(HE 14964099943291955805),(HE 2133342785829751743),(HE 12597320458931460395),(HE 14231973732700496765)],[(HE 8550981875573509782),(HE 2858337464081818786),(HE 1354320643661376976),(HE 9896485743924246057),(HE 12904055389388782172)],[0,0,0,0,0]),([(HE 14178688784148464391),(HE 5014362777824799465),(HE 5011415569593850042),(HE 332274735539205937),(HE 8018366332733394401)],[(HE 8674923682226779065),(HE 8867587237663779978),(HE 4426660936701666409),(HE 11270831681319588889),(HE 12952576904251514287)],[0,0,0,0,0]),([(HE 15001771652174356310),(HE 7747883144695441890),(HE 9207552868839094995),(HE 5385089637620974358),(HE 16722342752344433768)],[(HE 8003591456343245359),(HE 11819681889755794265),(HE 3033324422812568055),(HE 4404224071888755760),(HE 4325139730022662365)],[0,0,0,0,0])]
private theorem ko:XX=SS.map (K3 (K4.map (fun r=>shift r 5))):=by decide+kernel
private def Vv:List V:=[[(HE 11914950311276253656),(HE 10269926062854267557),(HE 3686746296942604294),(HE 16482566744527122768),(HE 2725005287225137859),(HE 12984317541210520268),(HE 16492192717219969199)],[(HE 6624821338155170026),(HE 9638237094123993326),(HE 16824791147572369075),(HE 7522688078309742848),(HE 14168382198302413850),(HE 77149337869478163),(HE 14479850068999981456)]]
private def Sn:List K2:=[([(HE 11914950311276253656),(HE 10269926062854267557),(HE 3686746296942604294),(HE 16482566744527122768),(HE 2725005287225137859)],[(HE 12984317541210520268),(HE 16492192717219969199),(HE 41784799606823729),(HE 5643339134623911883),(HE 3855843212982077532)],[0,0,0,0,0]),([(HE 6624821338155170026),(HE 9638237094123993326),(HE 16824791147572369075),(HE 7522688078309742848),(HE 14168382198302413850)],[(HE 77149337869478163),(HE 14479850068999981456),(HE 11571278250151246940),(HE 15083262398912999568),(HE 3114745372118265737)],[0,0,0,0,0])]
private theorem kb:Sn=Vv.map (K3 (K4.map (fun r=>shift r 5))):=by decide+kernel
private def Xb:List V:=Vn++Vq++W1++W2++WC++Wd++Wf++Wg++Wl++SS++Vv
private def M5:List K2:=SW++Sm++Sq++Su++Sz++T2++T4++T7++X3++XX++Sn
private theorem kZ:M5=Xb.map (K3 (K4.map (fun r=>shift r 5))):=by
 simp only [M5,Xb,List.map_append,ka,kc,ke,kf,kg,kh,ki,kj,kk,ko,kb]
private theorem ZH (v:List F) (q:F) (h:∀r∈K4,see η v q r=0):
 val η (vp v 0) [1,0,0,0,0]=0:=by
 have h0:=transport η v q _ h 0 _ _ j5
 have h1:=transport η v q _ h 1 _ _ ja
 have h2:=transport η v q _ h 2 _ _ ft
 have h3:=transport η v q _ h 3 _ _ j3
 have h4:=transport η v q _ h 4 _ _ k8
 have h5:=transport η v q _ h 5 _ _ kZ
 have r0:K6 η (vp v 0) q (col LP 0)=val η (vp v 0) [1,0,0,0,0]:=by
  rw[show (col LP 0)=[1,0,0,0,0]::List.replicate 30 K5 by decide+kernel,K6,K8 η _ _ _ (by simp),mul_zero,add_zero]
 have r1:K6 η (vp v 1) q (K7 (col LP 1) (col Lq 0))=0:=by
  apply K8
  decide+kernel
 have r2:K6 η (vp v 2) q (K7 (K7 (List.replicate (2^0) []++(col LP 2)) (col Lq 1)) (col Ls 0))=0:=by
  apply K8
  decide+kernel
 have r3:K6 η (vp v 3) q (K7 (K7 (List.replicate (2^1) []++(col Lq 2)) (col Ls 1)) (col Lw 0))=0:=by
  apply K8
  decide+kernel
 have r4:K6 η (vp v 4) q (K7 (K7 (List.replicate (2^2) []++(col Ls 2)) (col Lw 1)) (col Lx 0))=0:=by
  apply K8
  decide+kernel
 have r5:K6 η (vp v 5) q (K7 (K7 (List.replicate (2^3) []++(col Lw 2)) (col Lx 1)) (col M5 0))=0:=by
  apply K8
  decide+kernel
 have r6:K6 η (vp v 6) q (K7 (List.replicate (2^4) []++(col Lx 2)) (col M5 1))=0:=by
  apply K8
  decide+kernel
 have r7:K6 η (vp v 7) q (List.replicate (2^5) []++(col M5 2))=0:=by
  apply K8
  decide+kernel
 simp only [MN,MT] at r0 r1 r2 r3 r4 r5 r6 r7 h0 h1 h2 h3 h4 h5
 linear_combination h0+h1+h2+h3+h4+h5 -r0 -r1 -r2 -r3 -r4 -r5 -r6 -r7
private def DUI:List K2:=[(a0,K5,c0),(a1,K5,c1),(a2,K5,c2),(a3,K5,c3),(a4,K5,c4),(a5,K5,c5),(a6,K5,c6)]
private def Xf:List V:=[[1,0,0,0,0,(HE 721717422554564494),(HE 11241736784413788205)]]
private def Xs:List K2:=[([1,0,0,0,0],[0,0,0,0,0],[(HE 18258384131613254899),(HE 16191416940701239218),(HE 3876938464753964151),(HE 3958418525424013406),(HE 17465798177628866488)])]
private theorem kq:Xs=Xf.map (K3 (DUI.map (fun r=>shift r 0))):=by decide+kernel
private def Xv:List V:=Xf
private def LR:List K2:=Xs
private theorem kp:LR=Xv.map (K3 (DUI.map (fun r=>shift r 0))):=by
 simp only [LR,Xv,List.map_append,kq]
private def kt:List V:=[]
private def MZ:List K2:=[]
private theorem ks:MZ=kt.map (K3 (DUI.map (fun r=>shift r 1))):=by
 rfl
private def Xx:List V:=[[(HE 18258384131613254899),(HE 16191416940701239218),(HE 3876938464753964151),(HE 3958418525424013406),(HE 17465798177628866488),(HE 449687479116474007),(HE 11913411008030549254)]]
private def Xy:List K2:=[([(HE 18258384131613254899),(HE 16191416940701239218),(HE 3876938464753964151),(HE 3958418525424013406),(HE 17465798177628866488)],[0,0,0,0,0],[(HE 11157180038474007876),(HE 3172567729851473843),(HE 982651525379501828),(HE 11401663395808400649),(HE 668687609794781444)])]
private theorem kv:Xy=Xx.map (K3 (DUI.map (fun r=>shift r 2))):=by decide+kernel
private def Xz:List V:=Xx
private def M8:List K2:=Xy
private theorem ku:M8=Xz.map (K3 (DUI.map (fun r=>shift r 2))):=by
 simp only [M8,Xz,List.map_append,kv]
private def ky:List V:=[]
private def Mc:List K2:=[]
private theorem kx:Mc=ky.map (K3 (DUI.map (fun r=>shift r 3))):=by
 rfl
private def Y5:List V:=[[(HE 11157180038474007876),(HE 3172567729851473843),(HE 982651525379501828),(HE 11401663395808400649),(HE 668687609794781444),(HE 6162517772401116712),0]]
private def Y6:List K2:=[([(HE 11157180038474007876),(HE 3172567729851473843),(HE 982651525379501828),(HE 11401663395808400649),(HE 668687609794781444)],[0,0,0,0,0],[0,0,0,0,0])]
private theorem l1:Y6=Y5.map (K3 (DUI.map (fun r=>shift r 4))):=by decide+kernel
private def Y7:List V:=Y5
private def M9:List K2:=Y6
private theorem kz:M9=Y7.map (K3 (DUI.map (fun r=>shift r 4))):=by
 simp only [M9,Y7,List.map_append,l1]
private theorem Daw (v:List F) (h:∀r∈DUI,see η v 1 r=0):
 val η (vp v 0) [1,0,0,0,0]=0:=by
 have h0:=transport η v 1 _ h 0 _ _ kp
 have h1:=transport η v 1 _ h 1 _ _ ks
 have h2:=transport η v 1 _ h 2 _ _ ku
 have h3:=transport η v 1 _ h 3 _ _ kx
 have h4:=transport η v 1 _ h 4 _ _ kz
 have r0:K6 η (vp v 0) 1 (col LR 0)=val η (vp v 0) [1,0,0,0,0]:=by
  rw[show (col LR 0)=[1,0,0,0,0]::List.replicate 0 K5 by decide+kernel,K6,K8 η _ _ _ (by simp),mul_zero,add_zero]
 have r1:K6 η (vp v 1) 1 (K7 (col LR 1) (col MZ 0))=0:=by
  apply K8
  decide+kernel
 have r2:K6 η (vp v 2) 1 (K7 (K7 (col LR 2) (col MZ 1)) (col M8 0))=0:=by
  apply K8
  decide+kernel
 have r3:K6 η (vp v 3) 1 (K7 (K7 (col MZ 2) (col M8 1)) (col Mc 0))=0:=by
  apply K8
  decide+kernel
 have r4:K6 η (vp v 4) 1 (K7 (K7 (col M8 2) (col Mc 1)) (col M9 0))=0:=by
  apply K8
  decide+kernel
 have r5:K6 η (vp v 5) 1 (K7 (col Mc 2) (col M9 1))=0:=by
  apply K8
  decide+kernel
 have r6:K6 η (vp v 6) 1 (col M9 2)=0:=by
  apply K8
  decide+kernel
 simp only [MN,MT,one_pow] at r0 r1 r2 r3 r4 r5 r6 h0 h1 h2 h3 h4
 linear_combination h0+h1+h2+h3+h4 -r0 -r1 -r2 -r3 -r4 -r5 -r6
private def L6:List K2:=[(K5,b0,c0),(K5,b1,c1),(K5,b2,c2),(K5,b3,c3),(K5,b4,c4),(K5,b5,c5),(K5,b6,c6)]
private def YD:List V:=[[(HE 9605216734671108963),(HE 5829213308838280519),(HE 4687663088020782387),(HE 9253559431910720695),(HE 11895844211308022400),1,0]]
private def YE:List K2:=[([0,0,0,0,0],[1,0,0,0,0],[(HE 8819763365643967202),(HE 10191705564796350057),(HE 3465920026121995376),(HE 11947712534591454491),(HE 6210339070102333501)])]
private theorem l3:YE=YD.map (K3 (L6.map (fun r=>shift r 0))):=by decide+kernel
private def YN:List V:=YD
private def Lg:List K2:=YE
private theorem l2:Lg=YN.map (K3 (L6.map (fun r=>shift r 0))):=by
 simp only [Lg,YN,List.map_append,l3]
private def YT:List V:=[[(HE 9032087678257484940),(HE 2134213156282405473),(HE 10121535144361424241),(HE 1411720013906877053),(HE 10259386360004103318),(HE 8819763365643967202),(HE 10191705564796350057)]]
private def YY:List K2:=[([0,0,0,0,0],[(HE 8819763365643967202),(HE 10191705564796350057),(HE 3465920026121995376),(HE 11947712534591454491),(HE 6210339070102333501)],[(HE 17369004466370023678),0,(HE 17142716798407226013),(HE 6204117020678100461),(HE 6612212069218686890)])]
private theorem l5:YY=YT.map (K3 (L6.map (fun r=>shift r 1))):=by decide+kernel
private def YZ:List V:=YT
private def Ln:List K2:=YY
private theorem l4:Ln=YZ.map (K3 (L6.map (fun r=>shift r 1))):=by
 simp only [Ln,YZ,List.map_append,l5]
private def Yd:List V:=[[(HE 11693062727425990437),(HE 413784174564768618),(HE 16048153865857673036),(HE 17668118067791152333),(HE 4913540413769801310),(HE 17369004466370023678),0]]
private def Yn:List K2:=[([0,0,0,0,0],[(HE 17369004466370023678),0,(HE 17142716798407226013),(HE 6204117020678100461),(HE 6612212069218686890)],[0,0,0,0,0])]
private theorem l7:Yn=Yd.map (K3 (L6.map (fun r=>shift r 2))):=by decide+kernel
private def Yt:List V:=Yd
private def MM:List K2:=Yn
private theorem l6:MM=Yt.map (K3 (L6.map (fun r=>shift r 2))):=by
 simp only [MM,Yt,List.map_append,l7]
private theorem DE0 (v:List F) (h:∀r∈L6,see η v 1 r=0):
 val η (vp v 1) [1,0,0,0,0]=0:=by
 have h0:=transport η v 1 _ h 0 _ _ l2
 have h1:=transport η v 1 _ h 1 _ _ l4
 have h2:=transport η v 1 _ h 2 _ _ l6
 have r0:K6 η (vp v 0) 1 (col Lg 0)=0:=by
  apply K8
  decide+kernel
 have r1:K6 η (vp v 1) 1 (K7 (col Lg 1) (col Ln 0))=val η (vp v 1) [1,0,0,0,0]:=by
  rw[show (K7 (col Lg 1) (col Ln 0))=[1,0,0,0,0]::List.replicate 0 K5 by decide+kernel,K6,K8 η _ _ _ (by simp),mul_zero,add_zero]
 have r2:K6 η (vp v 2) 1 (K7 (K7 (col Lg 2) (col Ln 1)) (col MM 0))=0:=by
  apply K8
  decide+kernel
 have r3:K6 η (vp v 3) 1 (K7 (col Ln 2) (col MM 1))=0:=by
  apply K8
  decide+kernel
 have r4:K6 η (vp v 4) 1 (col MM 2)=0:=by
  apply K8
  decide+kernel
 simp only [MN,MT,one_pow] at r0 r1 r2 r3 r4 h0 h1 h2
 linear_combination h0+h1+h2 -r0 -r1 -r2 -r3 -r4
private def Md:List K2:=[(K5,K5,c0),(K5,K5,c1),(K5,K5,c2),(K5,K5,c3),(K5,K5,c4),(K5,K5,c5),(K5,K5,c6)]
private def Yz:List V:=[[(HE 12272320394818760913),(HE 8629908978041007212),(HE 8026416089107069885),(HE 4686171688000989930),(HE 3389905386577656542),0,0]]
private def Z2:List K2:=[([0,0,0,0,0],[0,0,0,0,0],[1,0,0,0,0])]
private theorem l9:Z2=Yz.map (K3 (Md.map (fun r=>shift r 0))):=by decide+kernel
private def Z3:List V:=Yz
private def Lo:List K2:=Z2
private theorem l8:Lo=Z3.map (K3 (Md.map (fun r=>shift r 0))):=by
 simp only [Lo,Z3,List.map_append,l9]
private theorem DE1 (v:List F) (h:∀r∈Md,see η v 1 r=0):
 val η (vp v 2) [1,0,0,0,0]=0:=by
 have h0:=transport η v 1 _ h 0 _ _ l8
 have r0:K6 η (vp v 0) 1 (col Lo 0)=0:=by
  apply K8
  decide+kernel
 have r1:K6 η (vp v 1) 1 (col Lo 1)=0:=by
  apply K8
  decide+kernel
 have r2:K6 η (vp v 2) 1 (col Lo 2)=val η (vp v 2) [1,0,0,0,0]:=by
  rw[show (col Lo 2)=[1,0,0,0,0]::List.replicate 0 K5 by decide+kernel,K6,K8 η _ _ _ (by simp),mul_zero,add_zero]
 simp only [MN,MT,one_pow] at r0 r1 r2 h0
 linear_combination h0 -r0 -r1 -r2
private theorem MP (w:List F) (r:F) (j:ℕ):
 vp (w.map (r*·)) j=(vp w j).map ((r^(2^j))*·):=by
 simp [vp,List.map_map,Function.comp_def,mul_pow]
private theorem Mo (v:List F):val η v K5=0:=by
 have z:=K8 η v 1 [K5] (by simp)
 simpa [K6] using z
private theorem L8 (x y z q r k:F) (w:List F) (a b c:V)
 (ha:k*x=r) (hb:k*y=r^2) (hc:k*z=q*r^4)
 (g:AJK η x y z w a b c):see η (w.map (r*·)) q (a,b,c)=0:=by
 unfold AJK at g
 have h:=congrArg (k*·) g
 simp only[mul_add,<-mul_assoc,ha,hb,hc,mul_zero,zero_mul,zero_add,add_zero] at h
 simp only [see,MP,Cpu,Mo,mul_zero,zero_add,add_zero]
 norm_num only[Nat.reducePow]
 linear_combination h
private theorem L9 (x y z q r k:F) (w:List F) (a b c:V)
 (ha:k*x=r) (hb:k*y=0) (hc:k*z=q*r^4)
 (g:AJK η x y z w a b c):see η (w.map (r*·)) q (a,K5,c)=0:=by
 unfold AJK at g
 have h:=congrArg (k*·) g
 simp only[mul_add,<-mul_assoc,ha,hb,hc,mul_zero,zero_mul,zero_add,add_zero] at h
 simp only [see,MP,Cpu,Mo,mul_zero,zero_add,add_zero]
 norm_num only[Nat.reducePow]
 linear_combination h
private theorem EH8 (x y z q r k:F) (w:List F) (a b c:V)
 (ha:k*x=0) (hb:k*y=r^2) (hc:k*z=q*r^4)
 (g:AJK η x y z w a b c):see η (w.map (r*·)) q (K5,b,c)=0:=by
 unfold AJK at g
 have h:=congrArg (k*·) g
 simp only[mul_add,<-mul_assoc,ha,hb,hc,mul_zero,zero_mul,zero_add,add_zero] at h
 simp only [see,MP,Cpu,Mo,mul_zero,zero_add,add_zero]
 norm_num only[Nat.reducePow]
 linear_combination h
private theorem LC (x y z q r k:F) (w:List F) (a b c:V)
 (ha:k*x=0) (hb:k*y=0) (hc:k*z=q*r^4)
 (g:AJK η x y z w a b c):see η (w.map (r*·)) q (K5,K5,c)=0:=by
 unfold AJK at g
 have h:=congrArg (k*·) g
 simp only[mul_add,<-mul_assoc,ha,hb,hc,mul_zero,zero_mul,zero_add,add_zero] at h
 simp only [see,MP,Cpu,Mo,mul_zero,zero_add,add_zero]
 norm_num only[Nat.reducePow]
 linear_combination h
private theorem kill [IsAlgClosed F] (w:List F) (x y z:F) (zn:z≠0)
 (head:∀ (r:F),r≠0 ->∀ j:ℕ,val η (vp (w.map (r*·)) j) [1,0,0,0,0]≠0)
 (g0:AJK η x y z w a0 b0 c0)
 (g1:AJK η x y z w a1 b1 c1)
 (g2:AJK η x y z w a2 b2 c2)
 (g3:AJK η x y z w a3 b3 c3)
 (g4:AJK η x y z w a4 b4 c4)
 (g5:AJK η x y z w a5 b5 c5)
 (g6:AJK η x y z w a6 b6 c6):False:=by
 by_cases xn:x=0
 .by_cases yn:y=0
  .let r:F:=1
   have rn:r≠0:=one_ne_zero
   let k:F:=1/z
   let q:F:=1
   have ha:k*x=0:=by rw[xn,mul_zero]
   have hb:k*y=0:=by rw[yn,mul_zero]
   have hc:k*z=q*r^4:=by simp [k,r,q,zn]
   apply head r rn 2
   apply DE1 η _
   simp only[Md,List.mem_cons,List.not_mem_nil,or_false]
   rintro a (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
   .exact LC η x y z q r k w a0 b0 c0 ha hb hc g0
   .exact LC η x y z q r k w a1 b1 c1 ha hb hc g1
   .exact LC η x y z q r k w a2 b2 c2 ha hb hc g2
   .exact LC η x y z q r k w a3 b3 c3 ha hb hc g3
   .exact LC η x y z q r k w a4 b4 c4 ha hb hc g4
   .exact LC η x y z q r k w a5 b5 c5 ha hb hc g5
   .exact LC η x y z q r k w a6 b6 c6 ha hb hc g6
  obtain ⟨r,hr⟩:=IsAlgClosed.exists_pow_nat_eq (z/y) (show 0<2 by decide)
  have rn:r≠0:=by intro h;rw[h,zero_pow (by decide:2≠(0:ℕ))] at hr;exact div_ne_zero zn yn hr.symm
  let k:F:=r^2/y
  let q:F:=1
  have ha:k*x=0:=by rw[xn,mul_zero]
  have hb:k*y=r^2:=by exact div_mul_cancel₀ _ yn
  have hc:k*z=q*r^4:=by unfold k q;rw[show r^4=(r^2)^2 by ring,hr];ring
  apply head r rn 1
  apply DE0 η _
  simp only[L6,List.mem_cons,List.not_mem_nil,or_false]
  rintro a (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  .exact EH8 η x y z q r k w a0 b0 c0 ha hb hc g0
  .exact EH8 η x y z q r k w a1 b1 c1 ha hb hc g1
  .exact EH8 η x y z q r k w a2 b2 c2 ha hb hc g2
  .exact EH8 η x y z q r k w a3 b3 c3 ha hb hc g3
  .exact EH8 η x y z q r k w a4 b4 c4 ha hb hc g4
  .exact EH8 η x y z q r k w a5 b5 c5 ha hb hc g5
  .exact EH8 η x y z q r k w a6 b6 c6 ha hb hc g6
 by_cases yn:y=0
 .obtain ⟨r,hr⟩:=IsAlgClosed.exists_pow_nat_eq (z/x) (show 0<3 by decide)
  have rn:r≠0:=by intro h;rw[h,zero_pow (by decide:3≠(0:ℕ))] at hr;exact div_ne_zero zn xn hr.symm
  let k:F:=r/x
  let q:F:=1
  have ha:k*x=r:=by exact div_mul_cancel₀ _ xn
  have hb:k*y=0:=by rw[yn,mul_zero]
  have hc:k*z=q*r^4:=by unfold k q;rw[show r^4=r*r^3 by ring,hr];ring
  apply head r rn 0
  apply Daw η _
  simp only[DUI,List.mem_cons,List.not_mem_nil,or_false]
  rintro a (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  .exact L9 η x y z q r k w a0 b0 c0 ha hb hc g0
  .exact L9 η x y z q r k w a1 b1 c1 ha hb hc g1
  .exact L9 η x y z q r k w a2 b2 c2 ha hb hc g2
  .exact L9 η x y z q r k w a3 b3 c3 ha hb hc g3
  .exact L9 η x y z q r k w a4 b4 c4 ha hb hc g4
  .exact L9 η x y z q r k w a5 b5 c5 ha hb hc g5
  .exact L9 η x y z q r k w a6 b6 c6 ha hb hc g6
 let r:=y/x
 have rn:r≠0:=div_ne_zero yn xn
 let k:F:=r/x
 let q:F:=(k*z)/r^4
 have ha:k*x=r:=by exact div_mul_cancel₀ _ xn
 have hb:k*y=r^2:=by unfold k r;ring
 have hc:k*z=q*r^4:=by exact (div_mul_cancel₀ _ (pow_ne_zero 4 rn)).symm
 apply head r rn 0
 apply ZH η _ q
 simp only[K4,List.mem_cons,List.not_mem_nil,or_false]
 rintro a (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
 .exact L8 η x y z q r k w a0 b0 c0 ha hb hc g0
 .exact L8 η x y z q r k w a1 b1 c1 ha hb hc g1
 .exact L8 η x y z q r k w a2 b2 c2 ha hb hc g2
 .exact L8 η x y z q r k w a3 b3 c3 ha hb hc g3
 .exact L8 η x y z q r k w a4 b4 c4 ha hb hc g4
 .exact L8 η x y z q r k w a5 b5 c5 ha hb hc g5
 .exact L8 η x y z q r k w a6 b6 c6 ha hb hc g6
theorem STU [IsAlgClosed F] (U:F[X]) (x y z:F)
 (eq:linear η Ai1=U+C x*U^64+C y*U^128+C z*U^256)
 (bound:U.natDegree<16384):False:=by
 have zn:z≠0:=by
  intro zz
  rw[zz,map_zero,zero_mul,add_zero] at eq
  exact A67.Mrf η U x y eq (by omega)
 obtain ⟨g0,g1,g2,g3,g4,g5,g6⟩:=ZT η U x y z eq bound
 apply kill η _ x y z zn _ g0 g1 g2 g3 g4 g5 g6
 intro r hr j
 simp [AAq,vp,val,hr,pow_ne_zero _ hr]
end
end ProximityPrize.SubmissionBinaryLower.ucG.A74
