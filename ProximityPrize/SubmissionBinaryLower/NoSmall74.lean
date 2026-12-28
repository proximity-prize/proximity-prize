import ProximityPrize.SubmissionBinaryLower.NoSmall73
import ProximityPrize.SubmissionBinaryLower.Unit67
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 36000000
set_option maxRecDepth 22000
namespace ProximityPrize.SubmissionBinaryLower.ucG.A74
open Polynomial ucw J65
open A73 (V fpow sc scale_vars sqBF val vplus vpow vsc)
noncomputable section
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F)
private def nt (j:ℕ):BF64:=atIndex row21 j
private theorem low (U:F[X]) (i j:ℕ) (h:i<j):
 (U^(2^j)).coeff (2^i)=0:=by
 by_contra nz
 obtain ⟨k,e,_⟩:=uiL U j _ nz
 have pos:k≠0:=by intro z;rw[z,zero_mul] at e;exact (pow_ne_zero i (by decide:(2:ℕ)≠0)) e
 have gt:2^i<2^j:=Nat.pow_lt_pow_right (by decide) h
 exact (not_le.mpr gt) (e.symm ▸ (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero pos)))
private theorem uAao (U:F[X]) (i j:ℕ) (h:j≤ i):
 (U^(2^j)).coeff (2^i)=(U.coeff (2^(i-j)))^(2^j):=by
 have eq:2^i=2^(i-j)*2^j:=by rw[←pow_add,Nat.sub_add_cancel h]
 rw[eq,power]
private def atU (U:F[X]) (j:ℕ):F:=U.coeff (2^j)
private theorem recurrence (U:F[X]) (x y z:F)
 (eq:linear η row21=U+C x*U^64+C y*U^128+C z*U^256) (j:ℕ):
 atU U j=η (nt j)+x*(if 6≤j then atU U (j-6) else 0)^64+
 y*(if 7≤j then atU U (j-7) else 0)^128+z*(if 8≤j then atU U (j-8) else 0)^256:=by
 have obs:=congrArg (fun p:F[X]=>p.coeff (2^j)) eq
 simp only[coeff_add,coeff_C_mul,uek] at obs
 have sh (i:ℕ):(U^(2^i)).coeff (2^j)=(if i≤j then atU U (j-i) else 0)^(2^i):=by
  split
  ·exact uAao U j i (by assumption)
  rw[low U j i (by omega),zero_pow (by positivity)]
 have a:=sh 6
 have b:=sh 7
 have c:=sh 8
 norm_num only [Nat.reducePow] at a b c
 rw[a,b,c] at obs
 unfold atU nt at *
 rw[obs]
 ring_nf
 simp [CharTwo.two_eq_zero]

private def times (u:V) (n:ℕ):V:=u.map (fun x=>fpow x n)
private def vp (u:List F) (n:ℕ):List F:=u.map (·^(2^n))
private def seed (x y z:F):List F:=[1,x,y,z,x*x^64]
private def coords (x y z:F):List F:=
 let w:=seed x y z
 w++(vp w 6).map (x*·)++(vp w 7).map (y*·)++(vp w 8).map (z*·)
private def mix : V → List V → V
 | a::as,p::ps => A73.plus (sc a p) (mix as ps)
 | _,_ => []
private theorem mix_ok (us:List F) (ps:List V) (hs:∀p∈ps,val η us p=0) (a:V):
 val η us (mix a ps)=0:=by
 induction ps generalizing a with
 | nil=>cases a <;> cases us <;> rfl
 | cons p ps ih=>
  cases a with
  | nil=>cases us <;> rfl
  | cons c cs=>
   rw[mix,vplus,vsc,hs p (by simp),ih (fun q h=>hs q (by simp [h])),mul_zero,add_zero]
private theorem vcat (us ws:List F) (p q:V) (h:p.length=us.length):
 val η (us++ws) (p++q)=val η us p + val η ws q:=by
 induction us generalizing p with
 | nil=>cases p <;> simp_all [val]
 | cons u us ih=>
  cases p with
  | nil=>simp at h
  | cons a p=>
   simp only[List.length_cons,Nat.succ.injEq] at h
   simp only [List.cons_append,val,ih p h,add_assoc]

private theorem four (x y z:F) (a b c d:V)
 (ha:a.length=5) (hb:b.length=5) (hc:c.length=5):
 val η (coords x y z) (a++b++c++d)=
 val η (seed x y z) a + x*val η (vp (seed x y z) 6) b+
 y*val η (vp (seed x y z) 7) c+z*val η (vp (seed x y z) 8) d:=by
 unfold coords
 dsimp only
 rw[vcat η _ _ _ _ (by simp[ha,hb,hc,seed,vp]),vcat η _ _ _ _ (by simp[ha,hb,seed,vp]),
   vcat η _ _ _ _ (by simp[ha,seed]),scale_vars,scale_vars,scale_vars]

private def block (j:ℕ) (a b c:V):V:=[nt j,0,0,0,0]++times a 6++times b 7++times c 8
private theorem block_eval (x y z:F) (j:ℕ) (a b c:V) (ha:a.length=5) (hb:b.length=5):
 val η (coords x y z) (block j a b c)=
 η (nt j)+x*(val η (seed x y z) a)^64+y*(val η (seed x y z) b)^128+
 z*(val η (seed x y z) c)^256:=by
 rw [block,four η x y z _ _ _ _ rfl (by simp[times,ha]) (by simp[times,hb])]
 unfold times vp
 rw[vpow,vpow,vpow]
 simp only [seed,val,map_zero,zero_mul,mul_one,zero_add,add_zero]
 rfl

private def nil5:V:=[0,0,0,0,0]
private def pad (a:V):V:=a++nil5++nil5++nil5
private theorem pad_eq (x y z:F) (a:V) (ha:a.length=5):
 val η (coords x y z) (pad a)=val η (seed x y z) a:=by
 rw [pad,four η x y z _ _ _ _ ha rfl rfl]
 simp [nil5,seed,vp,val]
private theorem sumzero (u v:F) (h:u+v=0):u=v:=by
 calc
  u=(u+v)+v:=by rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
  _=v:=by rw[h,zero_add]
private def initial (j:ℕ):V:=[nt j,if 6≤j then fpow (nt (j-6)) 6 else 0,
 if 7≤j then fpow (nt (j-7)) 7 else 0,if 8≤j then fpow (nt (j-8)) 8 else 0,0]
private theorem early (U:F[X]) (x y z:F)
 (eq:linear η row21=U+C x*U^64+C y*U^128+C z*U^256) (j:ℕ) (hj:j<12):
 atU U j=val η (seed x y z) (initial j):=by
 have base (i:ℕ) (hi:i<6):atU U i=η (nt i):=by
  rw[recurrence η U x y z eq i,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  simp
 rw[recurrence η U x y z eq j]
 simp only [seed,initial,val,base (j-6) (by omega),base (j-7) (by omega),base (j-8) (by omega)]
 split_ifs <;> simp only [sqBF,map_zero,map_pow,add_zero,zero_mul,mul_zero,mul_one] <;> ring
private def u0:V:=[(elt 15106501456131604877),0,0,0,0]
private def u1:V:=[(elt 16495366075478174036),0,0,0,0]
private def u2:V:=[(elt 6968005807143142718),0,0,0,0]
private def u3:V:=[(elt 6599959795977431681),0,0,0,0]
private def u4:V:=[(elt 6318006798845402184),0,0,0,0]
private def u5:V:=[(elt 9920348466408400594),0,0,0,0]
private def u6:V:=[(elt 12386826283731707369),(elt 15776615452011589994),0,0,0]
private def u7:V:=[(elt 2627256842609167987),(elt 13079965823420167971),(elt 9006642936794939049),0,0]
private def u8:V:=[(elt 16505615542411941983),(elt 3162111720077805102),(elt 17485441863809030196),(elt 14155681268398310042),0]
private def u9:V:=[(elt 2605943247650469149),(elt 12007431837923591187),(elt 7756620742453914083),(elt 4768093570961159398),0]
private def u10:V:=[(elt 6281003321732852859),(elt 16458379890823481085),(elt 13315640513145187624),(elt 15777439607717336542),0]
private def u11:V:=[(elt 92055202510182831),(elt 7825478973355827276),(elt 645572570188276247),(elt 11588649885549773853),0]
private def u12:V:=[(elt 14619036158785730155),(elt 13655157781928194160),(elt 14656641305371851495),(elt 469314416085789630),(elt 7805619732006998022)]
private def u13:V:=[(elt 1235913781237606087),(elt 12148456916890081683),(elt 13175078209563284669),(elt 18297891247119922794),(elt 10973673401772121648)]
private def f12:V:=block 12 u6 u5 u4
private def f13:V:=block 13 u7 u6 u5
private def f14:V:=block 14 u8 u7 u6
private def f15:V:=block 15 u9 u8 u7
private def f16:V:=block 16 u10 u9 u8
private def f17:V:=block 17 u11 u10 u9
private def f18:V:=block 18 u12 u11 u10
private def f19:V:=block 19 u13 u12 u11
private def f20:V:=block 20 nil5 u13 u12
private def f21:V:=block 21 nil5 nil5 u13
private def e0:V:=[0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def e1:V:=[0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0]
private def e2:V:=[0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0]
private def e3:V:=[0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def a0:V:=[1,0,0,0,0]
private def b0:V:=[0,0,(elt 3300110141598072345),(elt 4615610298271840099),(elt 10478453638091005916)]
private def c0:V:=[(elt 13112298556776684924),(elt 7373640019778366787),(elt 826371217226197271),(elt 8180653664487064431),(elt 14880164432428536579)]
private def a1:V:=[0,1,0,0,0]
private def b1:V:=[0,0,(elt 6218139468512991169),(elt 2828704637206556170),(elt 3997111580157089143)]
private def c1:V:=[(elt 11002085349715013999),(elt 11947569815655368637),(elt 4600305130793814601),(elt 1493644923771679593),(elt 4330431542101896404)]
private def a2:V:=[0,0,1,0,0]
private def b2:V:=[0,0,(elt 16278650807296725),(elt 14534018710651628888),(elt 7337897441785654269)]
private def c2:V:=[(elt 11337211834311823053),(elt 2806375175304985758),(elt 12665155819038758041),(elt 2464403750496580632),(elt 9668932452486305410)]
private def a3:V:=[0,0,0,1,0]
private def b3:V:=[0,0,(elt 18336970565671812575),(elt 17332081121404902108),(elt 110099454525518337)]
private def c3:V:=[(elt 6794924158992749582),(elt 6156746517936171780),(elt 14739404204781931724),(elt 17136675309407512369),(elt 12288032746158340289)]
private def a4:V:=[0,0,0,0,1]
private def b4:V:=[0,0,(elt 6219179527913001596),(elt 3705916766057649570),(elt 11262559246686886497)]
private def c4:V:=[(elt 14184975041969630080),(elt 16726437554140634338),(elt 16943619632438668162),(elt 2425289189913916572),(elt 16187107866723964100)]
private def a5:V:=[0,0,0,0,0]
private def b5:V:=[1,0,(elt 17620525495454832476),(elt 9764648934813035375),(elt 8021697683071798117)]
private def c5:V:=[(elt 13698115228881407758),(elt 3330895656701519811),(elt 14258837916184122798),(elt 16811662322655525958),(elt 11347234560863371922)]
private def a6:V:=[0,0,0,0,0]
private def b6:V:=[0,1,(elt 5372564768084777044),(elt 10080192556262003736),(elt 18252108188386880389)]
private def c6:V:=[(elt 9146281341987753541),(elt 18443165528438565224),(elt 15243103649135821713),(elt 9662234720813496878),(elt 15195527286344428916)]
private def Good (x y z:F) (w:List F) (a b c:V):Prop:=
 x*val η w a+y*val η (vp w 1) b+z*val η (vp w 2) c=0
private theorem conseq (U:F[X]) (x y z:F)
 (eq:linear η row21=U+C x*U^64+C y*U^128+C z*U^256)
 (bound:U.natDegree<16384):
 Good η x y z (vp (seed x y z) 6) a0 b0 c0 ∧
 Good η x y z (vp (seed x y z) 6) a1 b1 c1 ∧
 Good η x y z (vp (seed x y z) 6) a2 b2 c2 ∧
 Good η x y z (vp (seed x y z) 6) a3 b3 c3 ∧
 Good η x y z (vp (seed x y z) 6) a4 b4 c4 ∧
 Good η x y z (vp (seed x y z) 6) a5 b5 c5 ∧
 Good η x y z (vp (seed x y z) 6) a6 b6 c6:=by
 have high (j:ℕ) (lo:14≤j):atU U j=0:=by
  exact coeff_eq_zero_of_natDegree_lt (bound.trans_le (Nat.pow_le_pow_right (by decide:0<(2:ℕ)) lo))
 have zero:val η (seed x y z) nil5=0:=by simp [nil5,val,seed]
 have he0:val η (coords x y z) e0=0:=by
  simp [e0,coords,seed,vp,val,CharTwo.add_self_eq_zero]
 have he1:val η (coords x y z) e1=0:=by
  simp [e1,coords,seed,vp,val,CharTwo.add_self_eq_zero]
 have he2:val η (coords x y z) e2=0:=by
  simp [e2,coords,seed,vp,val,CharTwo.add_self_eq_zero]
 have he3:val η (coords x y z) e3=0:=by
  simp [e3,coords,seed,vp,val,CharTwo.add_self_eq_zero]
 have h4:atU U 4=val η (seed x y z) u4:=by
  rw[early η U x y z eq 4 (by decide),show initial 4=u4 by decide +kernel]
 have h5:atU U 5=val η (seed x y z) u5:=by
  rw[early η U x y z eq 5 (by decide),show initial 5=u5 by decide +kernel]
 have h6:atU U 6=val η (seed x y z) u6:=by
  rw[early η U x y z eq 6 (by decide),show initial 6=u6 by decide +kernel]
 have h7:atU U 7=val η (seed x y z) u7:=by
  rw[early η U x y z eq 7 (by decide),show initial 7=u7 by decide +kernel]
 have h8:atU U 8=val η (seed x y z) u8:=by
  rw[early η U x y z eq 8 (by decide),show initial 8=u8 by decide +kernel]
 have h9:atU U 9=val η (seed x y z) u9:=by
  rw[early η U x y z eq 9 (by decide),show initial 9=u9 by decide +kernel]
 have h10:atU U 10=val η (seed x y z) u10:=by
  rw[early η U x y z eq 10 (by decide),show initial 10=u10 by decide +kernel]
 have h11:atU U 11=val η (seed x y z) u11:=by
  rw[early η U x y z eq 11 (by decide),show initial 11=u11 by decide +kernel]
 have hf14:val η (coords x y z) f14=0:=by
  have h:=recurrence η U x y z eq 14
  rw[ite_eq_left (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at h
  norm_num only[Nat.reduceSub] at h
  rw[h8,h7,h6,high 14 (by decide)] at h
  rw[f14,block_eval η x y z _ _ _ _ rfl rfl]
  exact h.symm
 have hf15:val η (coords x y z) f15=0:=by
  have h:=recurrence η U x y z eq 15
  rw[ite_eq_left (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at h
  norm_num only[Nat.reduceSub] at h
  rw[h9,h8,h7,high 15 (by decide)] at h
  rw[f15,block_eval η x y z _ _ _ _ rfl rfl]
  exact h.symm
 have hf16:val η (coords x y z) f16=0:=by
  have h:=recurrence η U x y z eq 16
  rw[ite_eq_left (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at h
  norm_num only[Nat.reduceSub] at h
  rw[h10,h9,h8,high 16 (by decide)] at h
  rw[f16,block_eval η x y z _ _ _ _ rfl rfl]
  exact h.symm
 have hf17:val η (coords x y z) f17=0:=by
  have h:=recurrence η U x y z eq 17
  rw[ite_eq_left (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at h
  norm_num only[Nat.reduceSub] at h
  rw[h11,h10,h9,high 17 (by decide)] at h
  rw[f17,block_eval η x y z _ _ _ _ rfl rfl]
  exact h.symm
 have pool18:∀p∈[f14,f15,f16,f17,e0,e1,e2,e3],val η (coords x y z) p=0:=by
  simp only[List.mem_cons,List.not_mem_nil,or_false]
  rintro p (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  ·exact hf14
  ·exact hf15
  ·exact hf16
  ·exact hf17
  ·exact he0
  ·exact he1
  ·exact he2
  ·exact he3
 have hf12:atU U 12=val η (coords x y z) f12:=by
  have h:=recurrence η U x y z eq 12
  rw[ite_eq_left (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at h
  norm_num only[Nat.reduceSub] at h
  rw[h6,h5,h4] at h
  rw[f12,block_eval η x y z _ _ _ _ rfl rfl]
  exact h
 have h12:atU U 12=val η (seed x y z) u12:=by
  have h:=mix_ok η _ _ pool18 [0,0,0,0,(elt 13655157781928194160),(elt 14656641305371851495),(elt 469314416085789630),(elt 7805619732006998022)]
  rw[show mix [0,0,0,0,(elt 13655157781928194160),(elt 14656641305371851495),(elt 469314416085789630),(elt 7805619732006998022)] [f14,f15,f16,f17,e0,e1,e2,e3]=A73.plus f12 (pad u12) by decide +kernel,vplus,pad_eq η _ _ _ _ rfl] at h
  exact hf12.trans (sumzero _ _ h)
 have hf13:atU U 13=val η (coords x y z) f13:=by
  have h:=recurrence η U x y z eq 13
  rw[ite_eq_left (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at h
  norm_num only[Nat.reduceSub] at h
  rw[h7,h6,h5] at h
  rw[f13,block_eval η x y z _ _ _ _ rfl rfl]
  exact h
 have h13:atU U 13=val η (seed x y z) u13:=by
  have h:=mix_ok η _ _ pool18 [(elt 489185400260644022),(elt 15959692700808773647),(elt 7059539840440564991),(elt 3425775241016855487),(elt 12148456916890081683),(elt 13175078209563284669),(elt 18297891247119922794),(elt 10973673401772121648)]
  rw[show mix [(elt 489185400260644022),(elt 15959692700808773647),(elt 7059539840440564991),(elt 3425775241016855487),(elt 12148456916890081683),(elt 13175078209563284669),(elt 18297891247119922794),(elt 10973673401772121648)] [f14,f15,f16,f17,e0,e1,e2,e3]=A73.plus f13 (pad u13) by decide +kernel,vplus,pad_eq η _ _ _ _ rfl] at h
  exact hf13.trans (sumzero _ _ h)
 have hf18:val η (coords x y z) f18=0:=by
  have h:=recurrence η U x y z eq 18
  rw[ite_eq_left (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at h
  norm_num only[Nat.reduceSub] at h
  rw[h12,h11,h10,high 18 (by decide)] at h
  rw[f18,block_eval η x y z _ _ _ _ rfl rfl]
  exact h.symm
 have hf19:val η (coords x y z) f19=0:=by
  have h:=recurrence η U x y z eq 19
  rw[ite_eq_left (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at h
  norm_num only[Nat.reduceSub] at h
  rw[h13,h12,h11,high 19 (by decide)] at h
  rw[f19,block_eval η x y z _ _ _ _ rfl rfl]
  exact h.symm
 have hf20:val η (coords x y z) f20=0:=by
  have h:=recurrence η U x y z eq 20
  rw[ite_eq_left (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at h
  norm_num only[Nat.reduceSub] at h
  rw[high 14 (by decide),h13,h12,high 20 (by decide)] at h
  rw[f20,block_eval η x y z _ _ _ _ rfl rfl,zero]
  exact h.symm
 have hf21:val η (coords x y z) f21=0:=by
  have h:=recurrence η U x y z eq 21
  rw[ite_eq_left (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at h
  norm_num only[Nat.reduceSub] at h
  rw[high 15 (by decide),high 14 (by decide),h13,high 21 (by decide)] at h
  rw[f21,block_eval η x y z _ _ _ _ rfl rfl,zero]
  exact h.symm
 have pool22:∀p∈[f14,f15,f16,f17,f18,f19,f20,f21,e0,e1,e2,e3],val η (coords x y z) p=0:=by
  simp only[List.mem_cons,List.not_mem_nil,or_false]
  rintro p (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  ·exact hf14
  ·exact hf15
  ·exact hf16
  ·exact hf17
  ·exact hf18
  ·exact hf19
  ·exact hf20
  ·exact hf21
  ·exact he0
  ·exact he1
  ·exact he2
  ·exact he3
 have sc1:vp (vp (seed x y z) 6) 1=vp (seed x y z) 7:=by
  simp only[vp,List.map_map,Function.comp_def,←pow_mul]
  rfl
 have sc2:vp (vp (seed x y z) 6) 2=vp (seed x y z) 8:=by
  simp only[vp,List.map_map,Function.comp_def,←pow_mul]
  rfl
 refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
 ·have h:=mix_ok η _ _ pool22 [(elt 9203019234380341763),(elt 17189283933030997047),(elt 7970504162176621278),(elt 8322059496582101536),(elt 10490167217970039698),(elt 12290259152000356495),(elt 9878720497959751131),(elt 12108281336936041205),0,0,0,0]
  rw[show mix [(elt 9203019234380341763),(elt 17189283933030997047),(elt 7970504162176621278),(elt 8322059496582101536),(elt 10490167217970039698),(elt 12290259152000356495),(elt 9878720497959751131),(elt 12108281336936041205),0,0,0,0] [f14,f15,f16,f17,f18,f19,f20,f21,e0,e1,e2,e3]=nil5++a0++b0++c0 by decide +kernel, four η _ _ _ _ _ _ _ rfl rfl rfl,zero,zero_add] at h
  unfold Good
  rw[sc1,sc2]
  exact h
 ·have h:=mix_ok η _ _ pool22 [(elt 3811705789630936957),(elt 7433297637669522049),(elt 8043096713452785647),(elt 14589865613982706135),(elt 18160184328066100480),(elt 12161702707206166361),(elt 772881576784857557),(elt 4983423427871500124),0,0,0,0]
  rw[show mix [(elt 3811705789630936957),(elt 7433297637669522049),(elt 8043096713452785647),(elt 14589865613982706135),(elt 18160184328066100480),(elt 12161702707206166361),(elt 772881576784857557),(elt 4983423427871500124),0,0,0,0] [f14,f15,f16,f17,f18,f19,f20,f21,e0,e1,e2,e3]=nil5++a1++b1++c1 by decide +kernel, four η _ _ _ _ _ _ _ rfl rfl rfl,zero,zero_add] at h
  unfold Good
  rw[sc1,sc2]
  exact h
 ·have h:=mix_ok η _ _ pool22 [(elt 3357218893265176263),(elt 12404409442958824210),(elt 18326473564527696415),(elt 2540127231720399142),(elt 14331920902396366241),(elt 2607160891404923714),(elt 11523049362081832209),(elt 6513352035092089714),0,0,0,0]
  rw[show mix [(elt 3357218893265176263),(elt 12404409442958824210),(elt 18326473564527696415),(elt 2540127231720399142),(elt 14331920902396366241),(elt 2607160891404923714),(elt 11523049362081832209),(elt 6513352035092089714),0,0,0,0] [f14,f15,f16,f17,f18,f19,f20,f21,e0,e1,e2,e3]=nil5++a2++b2++c2 by decide +kernel, four η _ _ _ _ _ _ _ rfl rfl rfl,zero,zero_add] at h
  unfold Good
  rw[sc1,sc2]
  exact h
 ·have h:=mix_ok η _ _ pool22 [(elt 291067680537300677),(elt 17552357377416554449),(elt 13940722854122910727),(elt 1733409572580627482),(elt 258721519268703907),(elt 18441251521884382206),(elt 7796762171719596579),(elt 16502016586730982524),0,0,0,0]
  rw[show mix [(elt 291067680537300677),(elt 17552357377416554449),(elt 13940722854122910727),(elt 1733409572580627482),(elt 258721519268703907),(elt 18441251521884382206),(elt 7796762171719596579),(elt 16502016586730982524),0,0,0,0] [f14,f15,f16,f17,f18,f19,f20,f21,e0,e1,e2,e3]=nil5++a3++b3++c3 by decide +kernel, four η _ _ _ _ _ _ _ rfl rfl rfl,zero,zero_add] at h
  unfold Good
  rw[sc1,sc2]
  exact h
 ·have h:=mix_ok η _ _ pool22 [(elt 2750943484666710780),(elt 6972580555305157872),(elt 4456989867310308657),(elt 9589784518913727946),(elt 10540234511315504357),(elt 4629384645462654537),(elt 10923829607895256289),(elt 8816086746573381875),0,0,0,0]
  rw[show mix [(elt 2750943484666710780),(elt 6972580555305157872),(elt 4456989867310308657),(elt 9589784518913727946),(elt 10540234511315504357),(elt 4629384645462654537),(elt 10923829607895256289),(elt 8816086746573381875),0,0,0,0] [f14,f15,f16,f17,f18,f19,f20,f21,e0,e1,e2,e3]=nil5++a4++b4++c4 by decide +kernel, four η _ _ _ _ _ _ _ rfl rfl rfl,zero,zero_add] at h
  unfold Good
  rw[sc1,sc2]
  exact h
 ·have h:=mix_ok η _ _ pool22 [(elt 254202989735271968),(elt 765616643564694391),(elt 16921763092461284770),(elt 15134132629928111011),(elt 3842763790502685126),(elt 4805019799766646251),(elt 15597286617123834433),(elt 17282441651706975579),0,0,0,0]
  rw[show mix [(elt 254202989735271968),(elt 765616643564694391),(elt 16921763092461284770),(elt 15134132629928111011),(elt 3842763790502685126),(elt 4805019799766646251),(elt 15597286617123834433),(elt 17282441651706975579),0,0,0,0] [f14,f15,f16,f17,f18,f19,f20,f21,e0,e1,e2,e3]=nil5++a5++b5++c5 by decide +kernel, four η _ _ _ _ _ _ _ rfl rfl rfl,zero,zero_add] at h
  unfold Good
  rw[sc1,sc2]
  exact h
 ·have h:=mix_ok η _ _ pool22 [(elt 8286222226317028651),(elt 16240049712818961389),(elt 12642631031528236651),(elt 8875146020710794135),(elt 6355875309217628139),(elt 17633200510863453667),(elt 15234554746456419484),(elt 13506987681420939387),0,0,0,0]
  rw[show mix [(elt 8286222226317028651),(elt 16240049712818961389),(elt 12642631031528236651),(elt 8875146020710794135),(elt 6355875309217628139),(elt 17633200510863453667),(elt 15234554746456419484),(elt 13506987681420939387),0,0,0,0] [f14,f15,f16,f17,f18,f19,f20,f21,e0,e1,e2,e3]=nil5++a6++b6++c6 by decide +kernel, four η _ _ _ _ _ _ _ rfl rfl rfl,zero,zero_add] at h
  unfold Good
  rw[sc1,sc2]
  exact h

private abbrev Trip:= V × V × V
private def see (v:List F) (q:F) (r:Trip):F:=
 val η v r.1+val η (vp v 1) r.2.1+q*val η (vp v 2) r.2.2
private def shift (r:Trip) (j:ℕ):Trip:=(times r.1 j,times r.2.1 j,times r.2.2 j)
private theorem iter (v:List F) (j k:ℕ):vp (vp v j) k=vp v (j+k):=by
 simp only [vp,List.map_map,Function.comp_def,←pow_mul,pow_add]
private theorem eval_shift (v:List F) (q:F) (r:Trip) (j:ℕ):
 see η (vp v j) (q^(2^j)) (shift r j)=(see η v q r)^(2^j):=by
 unfold see shift
 dsimp only
 rw[iter,iter,Nat.add_comm j 1,Nat.add_comm j 2,←iter,←iter]
 unfold vp times
 rw[vpow,vpow,vpow,add_pow_char_pow _ _ 2 j,add_pow_char_pow _ _ 2 j,mul_pow]
private def triMix (rows:List Trip) (w:V):Trip:=
 (mix w (rows.map Prod.fst),mix w (rows.map (fun r=>r.2.1)),mix w (rows.map (fun r=>r.2.2)))
private theorem tri_ok (v:List F) (q:F) (rows:List Trip)
 (hs:∀r∈rows,see η v q r=0) (w:V):see η v q (triMix rows w)=0:=by
 induction rows generalizing w with
 | nil=>cases w <;> simp [see,triMix,mix,val]
 | cons r rs ih=>
   cases w with
   | nil=>simp [see,triMix,mix,val]
   | cons a w=>
    have hv:=hs r (by simp)
    have hi:=ih (fun t ht=>hs t (by simp [ht])) w
    simp only [see,triMix,List.map_cons,mix,vplus,vsc] at hv hi ⊢
    linear_combination η a * hv + hi
private def evs (v:List F) (q:F) : List V → F
 | [] => 0
 | r::rs => val η v r+q*evs v q rs
private def poly (v:List F) (q b:F) (ps:List Trip):F:=
 evs η v q (ps.map Prod.fst) + evs η (vp v 1) q (ps.map (fun r=>r.2.1)) +
 b*evs η (vp v 2) q (ps.map (fun r=>r.2.2))
private theorem poly_ok (v:List F) (q b:F) (rows:List Trip)
 (hs:∀r∈rows,see η v b r=0) (weights:List V):
 poly η v q b (weights.map (triMix rows))=0:=by
 induction weights with
 | nil=>simp [poly,evs]
 | cons r rs ih=>
  have h:=tri_ok η v b rows hs r
  simp only[poly,List.map_cons,evs,see] at ih h ⊢
  linear_combination h+q*ih
private def pplus : List V → List V → List V
 | [], w=>w
 | a::as, []=>a::as
 | a::as,b::bs=>A73.plus a b::pplus as bs
private theorem evs_plus (v:List F) (q:F) (p r:List V):
 evs η v q (pplus p r)=evs η v q p+evs η v q r:=by
 induction p generalizing r with
 | nil=>simp [evs,pplus]
 | cons a p ih=>
   cases r with
   | nil=>simp [evs,pplus]
   | cons b r=>rw[pplus,evs,evs,evs,vplus,ih];ring
private theorem evs_pad (v:List F) (q:F) (p:List V) (j:ℕ):
 evs η v q (List.replicate j []++p)=q^j*evs η v q p:=by
 induction j with
 | zero=>simp
 | succ j ih=>rw[List.replicate_succ,List.cons_append,evs,ih,pow_succ];cases v <;> simp [val] <;> ring
private theorem evs_zero (v:List F) (q:F) (p:List V) (h:∀r∈p,r=nil5∨r=[]):
 evs η v q p=0:=by
 have hn:val η v nil5=0:=by
  unfold nil5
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
     | cons d v=>cases v <;> simp [val]
 induction p with
 | nil=>rfl
 | cons a p ih=>
   rw[evs,ih (fun r hr=>h r (by simp [hr])),mul_zero,add_zero]
   rcases h a (by simp) with rfl|rfl
   ·exact hn
   cases v <;> rfl
private def col (p:List Trip) (i:ℕ):List V:=
 match i with
 | 0=>p.map Prod.fst
 | 1=>p.map (fun r=>r.2.1)
 | _=>p.map (fun r=>r.2.2)
private theorem transport (v:List F) (q:F) (rows:List Trip) (h:∀r∈rows,see η v q r=0)
 (j:ℕ) (w:List V) (p:List Trip) (hp:p=w.map (triMix (rows.map (fun r=>shift r j)))):
 evs η (vp v j) q (col p 0)+evs η (vp v (j+1)) q (col p 1)+
 q^(2^j)*evs η (vp v (j+2)) q (col p 2)=0:=by
 have ht:∀t∈rows.map (fun r=>shift r j), see η (vp v j) (q^(2^j)) t=0:=by
  intro t h0
  obtain ⟨u,hu,eq⟩:=List.mem_map.mp h0
  rw[←eq,eval_shift,h u hu,zero_pow (by positivity)]
 rw[hp,←iter,←iter]
 exact poly_ok η (vp v j) q _ _ ht w
private def jet0:List Trip:=[(a0,b0,c0),(a1,b1,c1),(a2,b2,c2),(a3,b3,c3),(a4,b4,c4),(a5,b5,c5),(a6,b6,c6)]
private def uA0P:List V:=[[1,0,0,0,0,(elt 11048851186164908442),(elt 2791222080495295203)],[0,0,0,0,0,(elt 11621702788937799956),(elt 6148312771681333096)],[0,0,0,0,0,(elt 5877895936774104504),(elt 5168367512415977010)],[0,0,0,0,0,(elt 2446894565759749191),(elt 11784428237276616730)]]
private def uA0X:List Trip:=[([1,0,0,0,0],[(elt 11048851186164908442),(elt 2791222080495295203),(elt 4885183075949132728),(elt 4564476014129899923),(elt 14358783717391360784)],[(elt 11658832714035816986),(elt 8579455603071297223),(elt 16164386995066269170),(elt 10992200769442771415),(elt 18112389598511054118)]),([0,0,0,0,0],[(elt 11621702788937799956),(elt 6148312771681333096),(elt 7597783204855349250),(elt 122232203474808170),(elt 1866229940603064664)],[(elt 7466835570384295836),(elt 3490100053217253137),(elt 18141817188485132000),(elt 13528956662764340196),(elt 1077697433992173984)]),([0,0,0,0,0],[(elt 5877895936774104504),(elt 5168367512415977010),(elt 14747334386447428934),(elt 1049408840485991818),(elt 4600213294346449373)],[(elt 16881356886193869778),(elt 2753139961112957225),(elt 16413780288051094487),(elt 16686622991805789875),(elt 2661809855526783771)]),([0,0,0,0,0],[(elt 2446894565759749191),(elt 11784428237276616730),(elt 5103029991960294852),(elt 5249600177558768284),(elt 2724593151599307076)],[(elt 5610281802377187591),(elt 2407399582772897678),(elt 15696722346669137687),(elt 5517092200303867806),(elt 1439905899576123944)])]
private theorem uCPj:uA0X=uA0P.map (triMix (jet0.map (fun r=>shift r 0))):=by decide +kernel
private def uA0Q:List V:=[[0,0,0,0,0,(elt 11204487607411622893),(elt 5253255824114344074)],[0,0,0,0,0,(elt 759026626314223224),(elt 5403709751965947958)],[0,0,0,0,0,(elt 2333509563516946051),(elt 6162710827319263121)],[0,0,0,0,0,(elt 18320505315242638667),(elt 17154995387702609900)]]
private def uA0Y:List Trip:=[([0,0,0,0,0],[(elt 11204487607411622893),(elt 5253255824114344074),(elt 7690130007236119092),(elt 7099150351816383910),(elt 10884685064307847988)],[(elt 14515785457802920255),(elt 13008940232742274896),(elt 12844307609787278993),(elt 11390914425971805509),(elt 17880391844262913675)]),([0,0,0,0,0],[(elt 759026626314223224),(elt 5403709751965947958),(elt 7255011027393798779),(elt 2975891384124902236),(elt 12452167301956188043)],[(elt 6539856084838846954),(elt 7163464178486790743),(elt 10517818330785667256),(elt 12827954175750967518),(elt 7919436114478725677)]),([0,0,0,0,0],[(elt 2333509563516946051),(elt 6162710827319263121),(elt 5986009699501068413),(elt 17392627873586385053),(elt 2418559442400197902)],[(elt 3331404807712095072),(elt 1982551789629693610),(elt 16274402481658727082),(elt 7715536270305586133),(elt 6248492734855705844)]),([0,0,0,0,0],[(elt 18320505315242638667),(elt 17154995387702609900),(elt 9733502084578158752),(elt 11316700898513256866),(elt 11531821363963005022)],[(elt 18037037886856646437),(elt 632096892728506079),(elt 5140228922823892580),(elt 7277471449605711033),(elt 4552814830395400263)])]
private theorem uCPk:uA0Y=uA0Q.map (triMix (jet0.map (fun r=>shift r 0))):=by decide +kernel
private def uA0R:List V:=[[0,0,0,0,0,(elt 7372914239788177410),(elt 17288032474494450476)],[0,0,0,0,0,(elt 3953502101809453670),(elt 18263115103929634633)],[0,0,0,0,0,(elt 13434301915468250355),(elt 17790736364049603101)],[0,0,0,0,0,(elt 13602781474134538732),(elt 8107152718783423209)]]
private def uA0Z:List Trip:=[([0,0,0,0,0],[(elt 7372914239788177410),(elt 17288032474494450476),(elt 7601507800716116134),(elt 851644982914970354),(elt 13380106849837902429)],[(elt 6778173730073811134),(elt 17759188574655268739),(elt 16472438166209803207),(elt 1186462665817649812),(elt 18167188735460572413)]),([0,0,0,0,0],[(elt 3953502101809453670),(elt 18263115103929634633),(elt 10572240757668503683),(elt 6478976237661428532),(elt 666013314592969858)],[(elt 542298435135887699),(elt 6425253595334119633),(elt 12415568654860249649),(elt 6542247695653805580),(elt 16854801680210330572)]),([0,0,0,0,0],[(elt 13434301915468250355),(elt 17790736364049603101),(elt 548597684276494476),(elt 9571704879382428908),(elt 16024246175976532273)],[(elt 16789523263548608092),(elt 16873432493966983078),(elt 2939094202993554036),(elt 622130845468094918),(elt 785096765057509468)]),([0,0,0,0,0],[(elt 13602781474134538732),(elt 8107152718783423209),(elt 17451591353895379294),(elt 3921324080238400877),(elt 1653740592182141168)],[(elt 12657762802572978843),(elt 10918685582702046151),(elt 123745163335009859),(elt 7533788892775079075),(elt 6440576351440925942)])]
private theorem uCPl:uA0Z=uA0R.map (triMix (jet0.map (fun r=>shift r 0))):=by decide +kernel
private def uA0S:List V:=[[0,0,0,0,0,(elt 8780477891311692304),(elt 10750776228624492216)],[0,0,0,0,0,(elt 7276681007392542331),(elt 15570379377131898024)],[0,0,0,0,0,(elt 11812626639437271225),(elt 10792177204079645730)],[0,0,0,0,0,(elt 8199566714427393183),(elt 12695870021583267374)]]
private def uA0a:List Trip:=[([0,0,0,0,0],[(elt 8780477891311692304),(elt 10750776228624492216),(elt 5773586831103996433),(elt 13285220839912134791),(elt 5708179046473669771)],[(elt 16389506797798693880),(elt 6020210058659114296),(elt 14906696067751451050),(elt 13097646882633217510),(elt 6873751657455557471)]),([0,0,0,0,0],[(elt 7276681007392542331),(elt 15570379377131898024),(elt 16176627206287908784),(elt 15448966945242412771),(elt 2279550405177161316)],[(elt 11377860225929051949),(elt 4748311257201307011),(elt 9321845295238512345),(elt 823494794579716333),(elt 1872519069869349503)]),([0,0,0,0,0],[(elt 11812626639437271225),(elt 10792177204079645730),(elt 5678549019071046047),(elt 8119257951576969402),(elt 14179193297080745839)],[(elt 4641055996164938883),(elt 3170761920920760669),(elt 1204984545855117891),(elt 10227442294381977409),(elt 10037192053695663867)]),([0,0,0,0,0],[(elt 8199566714427393183),(elt 12695870021583267374),(elt 18015000625351732358),(elt 5971785314843128650),(elt 678615069700140450)],[(elt 6710271634653774677),(elt 1301529106579327959),(elt 10513667291537284808),(elt 6244104775133859497),(elt 220549853015310018)])]
private theorem uCPm:uA0a=uA0S.map (triMix (jet0.map (fun r=>shift r 0))):=by decide +kernel
private def uA0T:List V:=[[0,0,0,0,0,(elt 7966558489077320185),(elt 2394043250145797464)],[0,0,0,0,0,(elt 17702270637553873932),(elt 7211791689539687239)],[0,0,0,0,0,(elt 10439108952129160086),(elt 17194228635228681332)],[0,0,0,0,0,(elt 2066016544933332613),(elt 16351226777055081353)]]
private def uA0b:List Trip:=[([0,0,0,0,0],[(elt 7966558489077320185),(elt 2394043250145797464),(elt 16101364089371128449),(elt 13068980517704642126),(elt 16945582899297872439)],[(elt 7500200275631801207),(elt 4073452247738646976),(elt 3627497332148324535),(elt 4289025201026729744),(elt 11547573729245348607)]),([0,0,0,0,0],[(elt 17702270637553873932),(elt 7211791689539687239),(elt 14944912415503386913),(elt 16293309032138809362),(elt 13863957034233734610)],[(elt 15132056125389831874),(elt 17723234464046621568),(elt 16410624197498563682),(elt 490243725755229421),(elt 14683069856783530105)]),([0,0,0,0,0],[(elt 10439108952129160086),(elt 17194228635228681332),(elt 4249482639467619613),(elt 12674965816149100568),(elt 16479197815136088848)],[(elt 5974069015913075202),(elt 14670413580456331008),(elt 6919025359328458027),(elt 3772228049331458619),(elt 14894293033498738816)]),([0,0,0,0,0],[(elt 2066016544933332613),(elt 16351226777055081353),(elt 16371708257352357146),(elt 6839284237179798647),(elt 11916212607855139122)],[(elt 15615983126520268144),(elt 5770479936503297722),(elt 8484416415259363096),(elt 6140151726164733845),(elt 87658567045273888)])]
private theorem uCPn:uA0b=uA0T.map (triMix (jet0.map (fun r=>shift r 0))):=by decide +kernel
private def uA0U:List V:=[[0,0,0,0,0,(elt 9268420241657664663),(elt 3588317999385057499)],[0,0,0,0,0,(elt 12506441261242167379),(elt 7523907493558200964)],[0,0,0,0,0,(elt 3025658048848085961),(elt 526289485476417044)],[0,0,0,0,0,(elt 11516710518154867126),(elt 17264163473619075610)]]
private def uA0c:List Trip:=[([0,0,0,0,0],[(elt 9268420241657664663),(elt 3588317999385057499),(elt 2516915195134903156),(elt 6858035253773380657),(elt 3365485881385050341)],[(elt 4386260596726745324),(elt 2163651658567031771),(elt 17793052208556614179),(elt 12251052971592640714),(elt 6343090094732070599)]),([0,0,0,0,0],[(elt 12506441261242167379),(elt 7523907493558200964),(elt 4545365039982745928),(elt 3883509081271494451),(elt 4581545795076334684)],[(elt 16608297873573007407),(elt 965450019243793),(elt 5221544516440624952),(elt 14292614749546713127),(elt 3989873899403461685)]),([0,0,0,0,0],[(elt 3025658048848085961),(elt 526289485476417044),(elt 1866144233290700627),(elt 10080058819696633695),(elt 6181909537172653241)],[(elt 639412882197368428),(elt 17869649177309766005),(elt 3323328345264045830),(elt 8971003637558978285),(elt 15779632083516336514)]),([0,0,0,0,0],[(elt 11516710518154867126),(elt 17264163473619075610),(elt 14380245117106124007),(elt 17851950925868522392),(elt 11683767601016705732)],[(elt 12678990112473522505),(elt 14525101742984298870),(elt 14648295017822488643),(elt 1540311118193766182),(elt 15808159638424935060)])]
private theorem uCPo:uA0c=uA0U.map (triMix (jet0.map (fun r=>shift r 0))):=by decide +kernel
private def uA0V:List V:=[[0,0,0,0,0,(elt 11353797770803490364),(elt 115369740961777164)],[0,0,0,0,0,(elt 7611783423851837973),(elt 17515368998688679061)],[0,0,0,0,0,(elt 15998848085789568671),(elt 8083356945117213850)],[0,0,0,0,0,(elt 15679637672812628377),(elt 65716269791004397)]]
private def uA0d:List Trip:=[([0,0,0,0,0],[(elt 11353797770803490364),(elt 115369740961777164),(elt 2121098431360344277),(elt 301889679228018513),(elt 14409837642833425002)],[(elt 8388983745917385832),(elt 7730007674856899918),(elt 5839947876495391554),(elt 5131116528249098639),(elt 6485605505644604518)]),([0,0,0,0,0],[(elt 7611783423851837973),(elt 17515368998688679061),(elt 18357077943297748765),(elt 7650044471667325355),(elt 4414172003805472496)],[(elt 17008289582483415401),(elt 16529287601664934237),(elt 13452163535269979708),(elt 11357865888574019781),(elt 3004904413551069840)]),([0,0,0,0,0],[(elt 15998848085789568671),(elt 8083356945117213850),(elt 4946457245917199677),(elt 15021714446135808595),(elt 17562303458147856863)],[(elt 10916405151516883828),(elt 7876817620808470928),(elt 14490237234374333823),(elt 12243688102575524677),(elt 17438180393189196870)]),([0,0,0,0,0],[(elt 15679637672812628377),(elt 65716269791004397),(elt 6640879040621662438),(elt 4889876142017995525),(elt 8228763269231262404)],[(elt 505674806849716213),(elt 9393078641728044141),(elt 9429065322097308932),(elt 7258066350370665726),(elt 7213227862595040546)])]
private theorem uCPp:uA0d=uA0V.map (triMix (jet0.map (fun r=>shift r 0))):=by decide +kernel
private def uA0W:List V:=[[0,0,0,0,0,(elt 10538968444661833280),(elt 1372550649170372248)],[0,0,0,0,0,(elt 9773665762781044934),(elt 3015582972621596904)],[0,0,0,0,0,(elt 9581598485154202339),(elt 14581395122792392830)]]
private def uA0e:List Trip:=[([0,0,0,0,0],[(elt 10538968444661833280),(elt 1372550649170372248),(elt 3179571204796262181),(elt 8195301310018180698),(elt 16842266246586827718)],[(elt 5138639685337353191),(elt 848772014810471001),(elt 6765649007652815240),(elt 18148619302217030957),(elt 14566833957389599792)]),([0,0,0,0,0],[(elt 9773665762781044934),(elt 3015582972621596904),(elt 11447937121677843140),(elt 14852432477297854568),(elt 14753663557031440482)],[(elt 4975944590439857724),(elt 8577052061813546417),(elt 13926743969972588221),(elt 12087371695330502414),(elt 8383153791115173637)]),([0,0,0,0,0],[(elt 9581598485154202339),(elt 14581395122792392830),(elt 18171222062417434077),(elt 5304197436519144703),(elt 5171662009113129170)],[(elt 12531440502731090716),(elt 6738856997080497136),(elt 3520663010791918734),(elt 5075135661581685533),(elt 5469732936933123209)])]
private theorem uCPq:uA0e=uA0W.map (triMix (jet0.map (fun r=>shift r 0))):=by decide +kernel
private def uA0f:List V:=uA0P++uA0Q++uA0R++uA0S++uA0T++uA0U++uA0V++uA0W
private def jet0x0:List Trip:=uA0X++uA0Y++uA0Z++uA0a++uA0b++uA0c++uA0d++uA0e
private theorem uCPi:jet0x0=uA0f.map (triMix (jet0.map (fun r=>shift r 0))):=by
 simp only [jet0x0,uA0f,List.map_append,uCPj,uCPk,uCPl,uCPm,uCPn,uCPo,uCPp,uCPq]
private def uA0g:List V:=[[(elt 11048851186164908442),(elt 2791222080495295203),(elt 4885183075949132728),(elt 4564476014129899923),(elt 14358783717391360784),(elt 8092969123179738514),(elt 12626930312517068582)],[(elt 11621702788937799956),(elt 6148312771681333096),(elt 7597783204855349250),(elt 122232203474808170),(elt 1866229940603064664),(elt 16474536441223657185),(elt 14770933273489444896)],[(elt 5877895936774104504),(elt 5168367512415977010),(elt 14747334386447428934),(elt 1049408840485991818),(elt 4600213294346449373),(elt 288344994850113380),(elt 17345818460898325149)],[(elt 2446894565759749191),(elt 11784428237276616730),(elt 5103029991960294852),(elt 5249600177558768284),(elt 2724593151599307076),(elt 1221254431490562015),(elt 9627868082690440957)]]
private def uA0o:List Trip:=[([(elt 11048851186164908442),(elt 2791222080495295203),(elt 4885183075949132728),(elt 4564476014129899923),(elt 14358783717391360784)],[(elt 8092969123179738514),(elt 12626930312517068582),(elt 11188309606267803439),(elt 16552565040142002040),(elt 1821898861499196597)],[(elt 16501221760559439026),(elt 2371010240256408889),(elt 15521970529663625734),(elt 9464854972921269593),(elt 1996708292232224607)]),([(elt 11621702788937799956),(elt 6148312771681333096),(elt 7597783204855349250),(elt 122232203474808170),(elt 1866229940603064664)],[(elt 16474536441223657185),(elt 14770933273489444896),(elt 3224927203586993255),(elt 7321436360448436374),(elt 46097012548888202)],[(elt 15586099383939522064),(elt 14430424044184451478),(elt 8359744344023607634),(elt 14824849892578902124),(elt 18427828099113547861)]),([(elt 5877895936774104504),(elt 5168367512415977010),(elt 14747334386447428934),(elt 1049408840485991818),(elt 4600213294346449373)],[(elt 288344994850113380),(elt 17345818460898325149),(elt 15815953027274744294),(elt 8039559153601221768),(elt 9092521385996266437)],[(elt 10330017886117466678),(elt 454948233908951185),(elt 12174949501429400515),(elt 8501041825370140812),(elt 1835307595364365069)]),([(elt 2446894565759749191),(elt 11784428237276616730),(elt 5103029991960294852),(elt 5249600177558768284),(elt 2724593151599307076)],[(elt 1221254431490562015),(elt 9627868082690440957),(elt 16805716253106632797),(elt 9023766907494517018),(elt 13668164575669674291)],[(elt 2697761276010080021),(elt 7676531180647684604),(elt 3718548932287453571),(elt 7399728564931749062),(elt 2709383019631352141)])]
private theorem uCPs:uA0o=uA0g.map (triMix (jet0.map (fun r=>shift r 1))):=by decide +kernel
private def uA0h:List V:=[[(elt 11204487607411622893),(elt 5253255824114344074),(elt 7690130007236119092),(elt 7099150351816383910),(elt 10884685064307847988),(elt 9065713425755776592),(elt 14015815526128334445)],[(elt 759026626314223224),(elt 5403709751965947958),(elt 7255011027393798779),(elt 2975891384124902236),(elt 12452167301956188043),(elt 8205893665499622269),(elt 5588302325197349077)],[(elt 2333509563516946051),(elt 6162710827319263121),(elt 5986009699501068413),(elt 17392627873586385053),(elt 2418559442400197902),(elt 231597147908332398),(elt 1153950065170122976)],[(elt 18320505315242638667),(elt 17154995387702609900),(elt 9733502084578158752),(elt 11316700898513256866),(elt 11531821363963005022),(elt 10120569687445064796),(elt 5777637339960990561)]]
private def uA0p:List Trip:=[([(elt 11204487607411622893),(elt 5253255824114344074),(elt 7690130007236119092),(elt 7099150351816383910),(elt 10884685064307847988)],[(elt 9065713425755776592),(elt 14015815526128334445),(elt 4799139638885814398),(elt 4342754318010285641),(elt 15197731076799661199)],[(elt 5623684322579023897),(elt 16022916412155226540),(elt 1782743412478324367),(elt 5448691223114489983),(elt 13330024344798130527)]),([(elt 759026626314223224),(elt 5403709751965947958),(elt 7255011027393798779),(elt 2975891384124902236),(elt 12452167301956188043)],[(elt 8205893665499622269),(elt 5588302325197349077),(elt 8640005807219507406),(elt 4251822598904122019),(elt 4585377001552142685)],[(elt 8544942076188295235),(elt 17127724975456304074),(elt 11740199305874268371),(elt 11355352942662819741),(elt 8829003041221071440)]),([(elt 2333509563516946051),(elt 6162710827319263121),(elt 5986009699501068413),(elt 17392627873586385053),(elt 2418559442400197902)],[(elt 231597147908332398),(elt 1153950065170122976),(elt 10321702368688888862),(elt 16117332395059437261),(elt 4222809743706283073)],[(elt 11226713920045256838),(elt 14430376337996923552),(elt 11867946389667119257),(elt 279467497128223382),(elt 12167337213105741104)]),([(elt 18320505315242638667),(elt 17154995387702609900),(elt 9733502084578158752),(elt 11316700898513256866),(elt 11531821363963005022)],[(elt 10120569687445064796),(elt 5777637339960990561),(elt 17424997855582888361),(elt 4688252190206548418),(elt 13322946654309224362)],[(elt 4543817798039347323),(elt 12665753617951311446),(elt 14308404354610637736),(elt 16244797486690222893),(elt 5100463304142879088)])]
private theorem uCPt:uA0p=uA0h.map (triMix (jet0.map (fun r=>shift r 1))):=by decide +kernel
private def uA0i:List V:=[[(elt 7372914239788177410),(elt 17288032474494450476),(elt 7601507800716116134),(elt 851644982914970354),(elt 13380106849837902429),(elt 9235445936854785226),(elt 17161169421566424560)],[(elt 3953502101809453670),(elt 18263115103929634633),(elt 10572240757668503683),(elt 6478976237661428532),(elt 666013314592969858),(elt 7998160891721743591),(elt 4393723949765594947)],[(elt 13434301915468250355),(elt 17790736364049603101),(elt 548597684276494476),(elt 9571704879382428908),(elt 16024246175976532273),(elt 5540837383758278428),(elt 7464344720795327464)],[(elt 13602781474134538732),(elt 8107152718783423209),(elt 17451591353895379294),(elt 3921324080238400877),(elt 1653740592182141168),(elt 8205506068801775420),(elt 11269486964673857203)]]
private def uA0q:List Trip:=[([(elt 7372914239788177410),(elt 17288032474494450476),(elt 7601507800716116134),(elt 851644982914970354),(elt 13380106849837902429)],[(elt 9235445936854785226),(elt 17161169421566424560),(elt 14646250086545137328),(elt 4488745225888661690),(elt 4909576368246768355)],[(elt 1896594081065526359),(elt 13407378708222877516),(elt 15820365785573911926),(elt 4195524759719577760),(elt 9140530358508298306)]),([(elt 3953502101809453670),(elt 18263115103929634633),(elt 10572240757668503683),(elt 6478976237661428532),(elt 666013314592969858)],[(elt 7998160891721743591),(elt 4393723949765594947),(elt 7742742504446053198),(elt 9502246271576492492),(elt 11773457653845565281)],[(elt 1177515698839538347),(elt 2305425845934102651),(elt 12003238242742862525),(elt 8906641478619841787),(elt 8993999752464661576)]),([(elt 13434301915468250355),(elt 17790736364049603101),(elt 548597684276494476),(elt 9571704879382428908),(elt 16024246175976532273)],[(elt 5540837383758278428),(elt 7464344720795327464),(elt 6165538251882909077),(elt 12014691795547496101),(elt 5823909999759912954)],[(elt 17455323011510847648),(elt 12433952907330760800),(elt 630371733881878883),(elt 16169685368070770733),(elt 15211363325818463390)]),([(elt 13602781474134538732),(elt 8107152718783423209),(elt 17451591353895379294),(elt 3921324080238400877),(elt 1653740592182141168)],[(elt 8205506068801775420),(elt 11269486964673857203),(elt 13245830710357236890),(elt 3593809455023449361),(elt 2512662653703336169)],[(elt 13023182913265500723),(elt 6321320300413117242),(elt 11041260938960645029),(elt 12460869598740604047),(elt 17486976416521882292)])]
private theorem uCPu:uA0q=uA0i.map (triMix (jet0.map (fun r=>shift r 1))):=by decide +kernel
private def uA0j:List V:=[[(elt 8780477891311692304),(elt 10750776228624492216),(elt 5773586831103996433),(elt 13285220839912134791),(elt 5708179046473669771),(elt 3514885685256368455),(elt 2568033079070380356)],[(elt 7276681007392542331),(elt 15570379377131898024),(elt 16176627206287908784),(elt 15448966945242412771),(elt 2279550405177161316),(elt 9309362298589599245),(elt 2975217185738660853)],[(elt 11812626639437271225),(elt 10792177204079645730),(elt 5678549019071046047),(elt 8119257951576969402),(elt 14179193297080745839),(elt 1225275694160095404),(elt 14944297155624916257)],[(elt 8199566714427393183),(elt 12695870021583267374),(elt 18015000625351732358),(elt 5971785314843128650),(elt 678615069700140450),(elt 4289738193929414981),(elt 9481177492199700725)]]
private def uA0r:List Trip:=[([(elt 8780477891311692304),(elt 10750776228624492216),(elt 5773586831103996433),(elt 13285220839912134791),(elt 5708179046473669771)],[(elt 3514885685256368455),(elt 2568033079070380356),(elt 8977615912526985609),(elt 6804653555707266112),(elt 3150600851277471003)],[(elt 3724264883926857742),(elt 4583025086736328740),(elt 10372779655753767485),(elt 4879160370812728463),(elt 17641234173109696493)]),([(elt 7276681007392542331),(elt 15570379377131898024),(elt 16176627206287908784),(elt 15448966945242412771),(elt 2279550405177161316)],[(elt 9309362298589599245),(elt 2975217185738660853),(elt 17231474600655862595),(elt 14226174658697856319),(elt 3501036287086966304)],[(elt 2321518642999472258),(elt 15107077952014570612),(elt 9311105982073635185),(elt 11767320395133884037),(elt 9620307129853779376)]),([(elt 11812626639437271225),(elt 10792177204079645730),(elt 5678549019071046047),(elt 8119257951576969402),(elt 14179193297080745839)],[(elt 1225275694160095404),(elt 14944297155624916257),(elt 12558385346354130315),(elt 2786971041189368574),(elt 14288760388869817173)],[(elt 12681540774954785824),(elt 6880733044760618986),(elt 18154163458086439034),(elt 8440096237343994144),(elt 9175961859092057242)]),([(elt 8199566714427393183),(elt 12695870021583267374),(elt 18015000625351732358),(elt 5971785314843128650),(elt 678615069700140450)],[(elt 4289738193929414981),(elt 9481177492199700725),(elt 2736569215357097013),(elt 3345515471666935041),(elt 7900317332874427247)],[(elt 561485483404274605),(elt 6183366503823705387),(elt 4307530670209693474),(elt 2886555397587878905),(elt 79686620678352333)])]
private theorem uCPv:uA0r=uA0j.map (triMix (jet0.map (fun r=>shift r 1))):=by decide +kernel
private def uA0k:List V:=[[(elt 7966558489077320185),(elt 2394043250145797464),(elt 16101364089371128449),(elt 13068980517704642126),(elt 16945582899297872439),(elt 6483477202519278953),(elt 12160139763072739172)],[(elt 17702270637553873932),(elt 7211791689539687239),(elt 14944912415503386913),(elt 16293309032138809362),(elt 13863957034233734610),(elt 12496621877540768254),(elt 18281736380472947060)],[(elt 10439108952129160086),(elt 17194228635228681332),(elt 4249482639467619613),(elt 12674965816149100568),(elt 16479197815136088848),(elt 14972037073556913005),(elt 11320933006690360134)],[(elt 2066016544933332613),(elt 16351226777055081353),(elt 16371708257352357146),(elt 6839284237179798647),(elt 11916212607855139122),(elt 18056738464442126817),(elt 7937968136846917014)]]
private def uA0s:List Trip:=[([(elt 7966558489077320185),(elt 2394043250145797464),(elt 16101364089371128449),(elt 13068980517704642126),(elt 16945582899297872439)],[(elt 6483477202519278953),(elt 12160139763072739172),(elt 16992882334089501738),(elt 5489207331843529670),(elt 2862439183761704191)],[(elt 14555083051671127942),(elt 1483173923819715799),(elt 3427013534792174673),(elt 11595547321255153123),(elt 1702067504335845767)]),([(elt 17702270637553873932),(elt 7211791689539687239),(elt 14944912415503386913),(elt 16293309032138809362),(elt 13863957034233734610)],[(elt 12496621877540768254),(elt 18281736380472947060),(elt 17700265732435047612),(elt 16035497519905616924),(elt 14955569726060734806)],[(elt 18336867462433354292),(elt 5175247881457238152),(elt 10375827083604224724),(elt 15032372142845287884),(elt 7353187881683326553)]),([(elt 10439108952129160086),(elt 17194228635228681332),(elt 4249482639467619613),(elt 12674965816149100568),(elt 16479197815136088848)],[(elt 14972037073556913005),(elt 11320933006690360134),(elt 9348663677992399975),(elt 1167414177268164844),(elt 10791981963658827688)],[(elt 7713017692694989427),(elt 6430916223579132700),(elt 3152247044288631867),(elt 13583335854593693120),(elt 10945213627740468095)]),([(elt 2066016544933332613),(elt 16351226777055081353),(elt 16371708257352357146),(elt 6839284237179798647),(elt 11916212607855139122)],[(elt 18056738464442126817),(elt 7937968136846917014),(elt 16207987901254087056),(elt 18236553678991552268),(elt 5417203174297567773)],[(elt 3882811862978806835),(elt 15598296236065020849),(elt 15104432273311095059),(elt 6302452545314009064),(elt 5556227642308086718)])]
private theorem uCPw:uA0s=uA0k.map (triMix (jet0.map (fun r=>shift r 1))):=by decide +kernel
private def uA0l:List V:=[[(elt 9268420241657664663),(elt 3588317999385057499),(elt 2516915195134903156),(elt 6858035253773380657),(elt 3365485881385050341),(elt 13204288764406922696),(elt 14041631478840840005)],[(elt 12506441261242167379),(elt 7523907493558200964),(elt 4545365039982745928),(elt 3883509081271494451),(elt 4581545795076334684),(elt 14903158277947836859),(elt 2668600847374075960)],[(elt 3025658048848085961),(elt 526289485476417044),(elt 1866144233290700627),(elt 10080058819696633695),(elt 6181909537172653241),(elt 16361005729633815596),(elt 13111285843640853312)],[(elt 11516710518154867126),(elt 17264163473619075610),(elt 14380245117106124007),(elt 17851950925868522392),(elt 11683767601016705732),(elt 17320038991942124679),(elt 16017415955355311204)]]
private def uA0t:List Trip:=[([(elt 9268420241657664663),(elt 3588317999385057499),(elt 2516915195134903156),(elt 6858035253773380657),(elt 3365485881385050341)],[(elt 13204288764406922696),(elt 14041631478840840005),(elt 17881701505545245595),(elt 955642510263632154),(elt 10354788062639308629)],[(elt 14914618628759481521),(elt 4905337755972740341),(elt 9764172626729470934),(elt 1330231810594383109),(elt 12241365496569694002)]),([(elt 12506441261242167379),(elt 7523907493558200964),(elt 4545365039982745928),(elt 3883509081271494451),(elt 4581545795076334684)],[(elt 14903158277947836859),(elt 2668600847374075960),(elt 315877734528594710),(elt 4381234358612100210),(elt 4710527921516991156)],[(elt 185587042175542760),(elt 13922904940489287605),(elt 5230767925924308869),(elt 807549609079844229),(elt 4892327841195397390)]),([(elt 3025658048848085961),(elt 526289485476417044),(elt 1866144233290700627),(elt 10080058819696633695),(elt 6181909537172653241)],[(elt 16361005729633815596),(elt 13111285843640853312),(elt 8903480527834328647),(elt 1297322433051913686),(elt 17939946575493688865)],[(elt 11505100630798165195),(elt 7686723210910213846),(elt 16548964584049123214),(elt 5953398336736724539),(elt 16724679513798847544)]),([(elt 11516710518154867126),(elt 17264163473619075610),(elt 14380245117106124007),(elt 17851950925868522392),(elt 11683767601016705732)],[(elt 17320038991942124679),(elt 16017415955355311204),(elt 1892468879513231133),(elt 2235395422565480443),(elt 8085819668469434582)],[(elt 839873266874360510),(elt 6791045856156616751),(elt 11792812299008357048),(elt 2758448050059259590),(elt 9789253710712777506)])]
private theorem uCPx:uA0t=uA0l.map (triMix (jet0.map (fun r=>shift r 1))):=by decide +kernel
private def uA0m:List V:=[[(elt 11353797770803490364),(elt 115369740961777164),(elt 2121098431360344277),(elt 301889679228018513),(elt 14409837642833425002),(elt 10240299963736521963),(elt 1617455307892521139)],[(elt 7611783423851837973),(elt 17515368998688679061),(elt 18357077943297748765),(elt 7650044471667325355),(elt 4414172003805472496),(elt 12443052323472620561),(elt 7072556230085993164)],[(elt 15998848085789568671),(elt 8083356945117213850),(elt 4946457245917199677),(elt 15021714446135808595),(elt 17562303458147856863),(elt 5496357658998405360),(elt 651938900494362088)],[(elt 15679637672812628377),(elt 65716269791004397),(elt 6640879040621662438),(elt 4889876142017995525),(elt 8228763269231262404),(elt 11594463636092373012),(elt 5305613410448159128)]]
private def uA0u:List Trip:=[([(elt 11353797770803490364),(elt 115369740961777164),(elt 2121098431360344277),(elt 301889679228018513),(elt 14409837642833425002)],[(elt 10240299963736521963),(elt 1617455307892521139),(elt 4781835243396619094),(elt 17984511201889697951),(elt 10896315096231281507)],[(elt 11661245814641101440),(elt 8760013582184870973),(elt 8301563517136109748),(elt 14648816720306161814),(elt 11868969291556090229)]),([(elt 7611783423851837973),(elt 17515368998688679061),(elt 18357077943297748765),(elt 7650044471667325355),(elt 4414172003805472496)],[(elt 12443052323472620561),(elt 7072556230085993164),(elt 2115432733707664004),(elt 16866243453963120726),(elt 10418465420352674440)],[(elt 15114735375250933941),(elt 13895293790070259603),(elt 469427486631155410),(elt 6574614811598753557),(elt 1815545731152720273)]),([(elt 15998848085789568671),(elt 8083356945117213850),(elt 4946457245917199677),(elt 15021714446135808595),(elt 17562303458147856863)],[(elt 5496357658998405360),(elt 651938900494362088),(elt 11979182383795085177),(elt 14494187928795837320),(elt 5324275895522035205)],[(elt 17906888780910603924),(elt 2809515190797898354),(elt 12249892212477436377),(elt 6465227073925546652),(elt 754826193555363591)]),([(elt 15679637672812628377),(elt 65716269791004397),(elt 6640879040621662438),(elt 4889876142017995525),(elt 8228763269231262404)],[(elt 11594463636092373012),(elt 5305613410448159128),(elt 7767319838639748870),(elt 497320736520551999),(elt 2213387602413451894)],[(elt 6914499710683071430),(elt 7474514250129149044),(elt 6963377477943659442),(elt 7221565829084836147),(elt 175588488335287372)])]
private theorem uCPy:uA0u=uA0m.map (triMix (jet0.map (fun r=>shift r 1))):=by decide +kernel
private def uA0n:List V:=[[(elt 10538968444661833280),(elt 1372550649170372248),(elt 3179571204796262181),(elt 8195301310018180698),(elt 16842266246586827718),(elt 14035063022104911540),(elt 2032101893929786871)],[(elt 9773665762781044934),(elt 3015582972621596904),(elt 11447937121677843140),(elt 14852432477297854568),(elt 14753663557031440482),(elt 13529764893630144239),(elt 5859058726009332045)],[(elt 9581598485154202339),(elt 14581395122792392830),(elt 18171222062417434077),(elt 5304197436519144703),(elt 5171662009113129170),(elt 5630119343016957764),(elt 12951170715553458553)],[0,0,0,0,0,(elt 10239742326604061041),(elt 11577319988724185911)]]
private def uA0v:List Trip:=[([(elt 10538968444661833280),(elt 1372550649170372248),(elt 3179571204796262181),(elt 8195301310018180698),(elt 16842266246586827718)],[(elt 14035063022104911540),(elt 2032101893929786871),(elt 11123932435705533734),(elt 15867610850991319301),(elt 17321501708465140941)],[(elt 4672260935112419315),(elt 528272871356353953),(elt 8149106470108313271),(elt 5098576525006147768),(elt 16452897490924354039)]),([(elt 9773665762781044934),(elt 3015582972621596904),(elt 11447937121677843140),(elt 14852432477297854568),(elt 14753663557031440482)],[(elt 13529764893630144239),(elt 5859058726009332045),(elt 12199065944401543268),(elt 2387769961084695728),(elt 3422400397031009832)],[(elt 16923504832674360210),(elt 13804123776103798288),(elt 7161895768337388740),(elt 17757210128709009801),(elt 12450635259488762701)]),([(elt 9581598485154202339),(elt 14581395122792392830),(elt 18171222062417434077),(elt 5304197436519144703),(elt 5171662009113129170)],[(elt 5630119343016957764),(elt 12951170715553458553),(elt 17498746789433280863),(elt 566524896595430836),(elt 9032931078762301045)],[(elt 18346591760646108379),(elt 15073003823193093607),(elt 13016251310911171820),(elt 1426909614764370276),(elt 670294895386661556)]),([0,0,0,0,0],[(elt 10239742326604061041),(elt 11577319988724185911),(elt 6613946508477992131),(elt 2064832233541457407),(elt 103801029799291318)],[(elt 15468372396612490843),(elt 16400437535628888791),(elt 12469865862907936190),(elt 7362842003986147496),(elt 3637596494267555266)])]
private theorem uCPz:uA0v=uA0n.map (triMix (jet0.map (fun r=>shift r 1))):=by decide +kernel
private def uA0w:List V:=uA0g++uA0h++uA0i++uA0j++uA0k++uA0l++uA0m++uA0n
private def jet0x1:List Trip:=uA0o++uA0p++uA0q++uA0r++uA0s++uA0t++uA0u++uA0v
private theorem uCPr:jet0x1=uA0w.map (triMix (jet0.map (fun r=>shift r 1))):=by
 simp only [jet0x1,uA0w,List.map_append,uCPs,uCPt,uCPu,uCPv,uCPw,uCPx,uCPy,uCPz]
private def uA0x:List V:=[[(elt 8092969123179738514),(elt 12626930312517068582),(elt 11188309606267803439),(elt 16552565040142002040),(elt 1821898861499196597),(elt 891852437221418140),(elt 7934734422660347339)],[(elt 5002708699653070075),(elt 13541405880659654375),(elt 14740930708194558357),(elt 18236996597370132801),(elt 18158485785883827116),(elt 13224015328185706775),(elt 9696330603716971198)],[(elt 7178719515235864824),(elt 13895832998853993868),(elt 2357955352219275014),(elt 15299504273887139692),(elt 8132339969529688677),(elt 2867006327260114594),(elt 12146805001291527320)],[(elt 18065174827415880717),(elt 11792694554372059092),(elt 788292460730506122),(elt 11144182578881363881),(elt 11051752904633395752),(elt 17348444630155770010),(elt 11586932213736800071)]]
private def uA05:List Trip:=[([(elt 8092969123179738514),(elt 12626930312517068582),(elt 11188309606267803439),(elt 16552565040142002040),(elt 1821898861499196597)],[(elt 891852437221418140),(elt 7934734422660347339),(elt 2638897513810232477),(elt 4704667060573588396),(elt 10934027216125139869)],[(elt 14687354913218093013),(elt 18061929708426458800),(elt 12380816696468191438),(elt 9974754324117607999),(elt 4251179691133207711)]),([(elt 5002708699653070075),(elt 13541405880659654375),(elt 14740930708194558357),(elt 18236996597370132801),(elt 18158485785883827116)],[(elt 13224015328185706775),(elt 9696330603716971198),(elt 560171860218562428),(elt 9794574598094232770),(elt 14250234611680348457)],[(elt 8135333933033330527),(elt 17921328219450251502),(elt 6790753155743775563),(elt 11994690482267858131),(elt 12790440955260852055)]),([(elt 7178719515235864824),(elt 13895832998853993868),(elt 2357955352219275014),(elt 15299504273887139692),(elt 8132339969529688677)],[(elt 2867006327260114594),(elt 12146805001291527320),(elt 3902022912767281905),(elt 3689623514622923658),(elt 40889467344042013)],[(elt 7387966686585172984),(elt 13538256802682030550),(elt 7154671204288696231),(elt 7772019241477232608),(elt 11492659844706810638)]),([(elt 18065174827415880717),(elt 11792694554372059092),(elt 788292460730506122),(elt 11144182578881363881),(elt 11051752904633395752)],[(elt 17348444630155770010),(elt 11586932213736800071),(elt 15823984519390696657),(elt 17827704125745641401),(elt 6903284625896102251)],[(elt 7372559126693711511),(elt 7745611880333991769),(elt 4347341723356313993),(elt 14649429006847410624),(elt 12186453020238681469)])]
private theorem uCP1:uA05=uA0x.map (triMix (jet0.map (fun r=>shift r 2))):=by decide +kernel
private def uA0y:List V:=[[(elt 3464494924570720087),(elt 16423186227392582115),(elt 11190334413196971881),(elt 8130182785890208215),(elt 13912390203474339495),(elt 14388156216465118394),(elt 15378889088672061263)],[(elt 13300076622551214658),(elt 17943653100598634373),(elt 14242442752818554463),(elt 11895460659837831142),(elt 14375878908192475094),(elt 4910957937644366970),(elt 10581847716360361503)],[(elt 6482069735183665796),(elt 8316490238250828471),(elt 2218235665690133670),(elt 7902207867284475411),(elt 6304215090741421676),(elt 7348489549727547446),(elt 2518455658483113363)],[(elt 11693872993431910204),(elt 5453079414224520651),(elt 1155258991215323907),(elt 3027285214389973527),(elt 17173217609776790366),(elt 7009555863366937709),(elt 16732490259441679895)]]
private def uA06:List Trip:=[([(elt 3464494924570720087),(elt 16423186227392582115),(elt 11190334413196971881),(elt 8130182785890208215),(elt 13912390203474339495)],[(elt 14388156216465118394),(elt 15378889088672061263),(elt 3755801140989203401),(elt 1754093527109684502),(elt 12844783217654916164)],[(elt 18127346075423943149),(elt 4214064844451139197),(elt 3458420565949531446),(elt 10672174738872933553),(elt 2124398880683028321)]),([(elt 13300076622551214658),(elt 17943653100598634373),(elt 14242442752818554463),(elt 11895460659837831142),(elt 14375878908192475094)],[(elt 4910957937644366970),(elt 10581847716360361503),(elt 16704102618717892281),(elt 17918455246634500663),(elt 13007166337803693740)],[(elt 10334686382328044461),(elt 10597020192241852320),(elt 9303351817082062629),(elt 887789216938109817),(elt 7709428542308304478)]),([(elt 6482069735183665796),(elt 8316490238250828471),(elt 2218235665690133670),(elt 7902207867284475411),(elt 6304215090741421676)],[(elt 7348489549727547446),(elt 2518455658483113363),(elt 9105562086314904072),(elt 548347874369396687),(elt 17024362856517375514)],[(elt 5389476533022264115),(elt 1743169843886385091),(elt 11751123323188752644),(elt 1335010204839364228),(elt 1611513717437320679)]),([(elt 11693872993431910204),(elt 5453079414224520651),(elt 1155258991215323907),(elt 3027285214389973527),(elt 17173217609776790366)],[(elt 7009555863366937709),(elt 16732490259441679895),(elt 15030774196945038634),(elt 12397818189674044569),(elt 1171106692196145698)],[(elt 9348373307202715244),(elt 14838492024485467181),(elt 12158676696515767403),(elt 1937946892167419864),(elt 3770427412025518756)])]
private theorem uCP2:uA06=uA0y.map (triMix (jet0.map (fun r=>shift r 2))):=by decide +kernel
private def uA0z:List V:=[[(elt 8825519531726705647),(elt 16639974254858126127),(elt 10093741191080558804),(elt 6536411608201602051),(elt 8866612702388773540),(elt 14879616634395794628),(elt 3432778832265319613)],[(elt 3526254651354768473),(elt 14595299211993368768),(elt 10370211542382082185),(elt 10640294124672662360),(elt 6880770967640695708),(elt 10893420934283762758),(elt 4892724194298400106)],[(elt 5432365568048739919),(elt 4520976188635630393),(elt 18004425623706740644),(elt 18191860879727296681),(elt 13347235094529633334),(elt 16716065914598532713),(elt 9856104735744225818)],[(elt 11015679617335109984),(elt 8525098434005874965),(elt 11464869706014043886),(elt 4142614694498964695),(elt 2899187895660124341),(elt 18251339480667393861),(elt 11438309418356464201)]]
private def uA07:List Trip:=[([(elt 8825519531726705647),(elt 16639974254858126127),(elt 10093741191080558804),(elt 6536411608201602051),(elt 8866612702388773540)],[(elt 14879616634395794628),(elt 3432778832265319613),(elt 13242380965729327322),(elt 6416002603059420305),(elt 13484170768746040685)],[(elt 2443745129854460025),(elt 8947245260045080475),(elt 6399983105304259609),(elt 7553581860229966674),(elt 962542337884607488)]),([(elt 3526254651354768473),(elt 14595299211993368768),(elt 10370211542382082185),(elt 10640294124672662360),(elt 6880770967640695708)],[(elt 10893420934283762758),(elt 4892724194298400106),(elt 9943296422858817540),(elt 5665569578324765804),(elt 6110776573092685437)],[(elt 1353381479199522313),(elt 13542568993305322546),(elt 17410462666707781253),(elt 16169462169667908103),(elt 1761991782159012084)]),([(elt 5432365568048739919),(elt 4520976188635630393),(elt 18004425623706740644),(elt 18191860879727296681),(elt 13347235094529633334)],[(elt 16716065914598532713),(elt 9856104735744225818),(elt 4156524082519663881),(elt 6354352035405954166),(elt 5387105824095737290)],[(elt 12758799477628140808),(elt 3706070496573592662),(elt 10330541218232806989),(elt 65057074082562204),(elt 9854085929355864493)]),([(elt 11015679617335109984),(elt 8525098434005874965),(elt 11464869706014043886),(elt 4142614694498964695),(elt 2899187895660124341)],[(elt 18251339480667393861),(elt 11438309418356464201),(elt 18341053583481300447),(elt 3895227903946260567),(elt 14860171410411915085)],[(elt 12797907164259354239),(elt 11771584450438659034),(elt 15064954402362117704),(elt 3265588082277090355),(elt 5513244085617666527)])]
private theorem uCP3:uA07=uA0z.map (triMix (jet0.map (fun r=>shift r 2))):=by decide +kernel
private def uA00:List V:=[[(elt 11488130544215808988),(elt 12980934104010930819),(elt 9016566584374804426),(elt 3955173459006560483),(elt 8275549967150819821),(elt 17682803560375143749),(elt 8127423235000122615)],[(elt 7080298766661373429),(elt 8846773235762280141),(elt 2449192672339665641),(elt 8118219951145447641),(elt 8066603627037732223),(elt 5097235081402882369),(elt 10247821962000319976)],[(elt 10153165623675246465),(elt 10268678823622981794),(elt 3392758663192957778),(elt 3296893597213407763),(elt 16120452287414343978),(elt 17753525828108652477),(elt 7554803438337570502)],[(elt 8926242205510481350),(elt 12651499316048611752),(elt 3837849995569434230),(elt 11782124765621676608),(elt 16638782194532234644),(elt 9514551868403191727),(elt 1913403731583477503)]]
private def uA08:List Trip:=[([(elt 11488130544215808988),(elt 12980934104010930819),(elt 9016566584374804426),(elt 3955173459006560483),(elt 8275549967150819821)],[(elt 17682803560375143749),(elt 8127423235000122615),(elt 6684792483284364171),(elt 3811612513344098023),(elt 11830743415582612714)],[(elt 13460702777371564902),(elt 11510511310917700991),(elt 17304333382209948531),(elt 5363421853741537723),(elt 909933012819955000)]),([(elt 7080298766661373429),(elt 8846773235762280141),(elt 2449192672339665641),(elt 8118219951145447641),(elt 8066603627037732223)],[(elt 5097235081402882369),(elt 10247821962000319976),(elt 8471548770099557419),(elt 2258397988800771158),(elt 11942844706147219739)],[(elt 2577393684150211965),(elt 11079566688888100234),(elt 5855636464111276591),(elt 10403498392721001283),(elt 1736211225362254296)]),([(elt 10153165623675246465),(elt 10268678823622981794),(elt 3392758663192957778),(elt 3296893597213407763),(elt 16120452287414343978)],[(elt 17753525828108652477),(elt 7554803438337570502),(elt 8554187708889199124),(elt 7155829877716856855),(elt 10104584695973019883)],[(elt 15931039199568776538),(elt 14643022753279366556),(elt 14615889579669423516),(elt 8919244490711374480),(elt 299618691801652692)]),([(elt 8926242205510481350),(elt 12651499316048611752),(elt 3837849995569434230),(elt 11782124765621676608),(elt 16638782194532234644)],[(elt 9514551868403191727),(elt 1913403731583477503),(elt 9004991565213747527),(elt 4535249036019030398),(elt 17042683400023290518)],[(elt 9239729123174047278),(elt 5720423060160561777),(elt 2101723615289414893),(elt 14560416655893924828),(elt 2245367984265839712)])]
private theorem uCP4:uA08=uA00.map (triMix (jet0.map (fun r=>shift r 2))):=by decide +kernel
private def uA01:List V:=[[(elt 353071144769308220),(elt 13460849702751939763),(elt 8807585950022714082),(elt 1912359451259327855),(elt 2645549950036572733),(elt 4089253108207027506),(elt 1269580028865865920)],[(elt 14229961995320511113),(elt 14209430065729925300),(elt 14408295580150250507),(elt 16504608219180839692),(elt 8056344130959371177),(elt 17850517637841932837),(elt 9392998509716191211)],[(elt 2177631964213069231),(elt 7559744154364000454),(elt 7062523652566259717),(elt 1656989382606048257),(elt 6773532962489987025),(elt 12402130276867574997),(elt 10272204551803499730)],[(elt 12141216312405656547),(elt 11943146650979777174),(elt 9289527421279995067),(elt 14505220973726858551),(elt 9628393689737101981),(elt 10562035213570840138),(elt 15530659459162015169)]]
private def uA09:List Trip:=[([(elt 353071144769308220),(elt 13460849702751939763),(elt 8807585950022714082),(elt 1912359451259327855),(elt 2645549950036572733)],[(elt 4089253108207027506),(elt 1269580028865865920),(elt 1215183071429247554),(elt 15745281198950358976),(elt 7866313773104797927)],[(elt 18333123822986690829),(elt 5997189963111178305),(elt 3694143482157321926),(elt 13614395065108554942),(elt 2892392062680256975)]),([(elt 14229961995320511113),(elt 14209430065729925300),(elt 14408295580150250507),(elt 16504608219180839692),(elt 8056344130959371177)],[(elt 17850517637841932837),(elt 9392998509716191211),(elt 16782594782887353778),(elt 9987487132318296698),(elt 13459260434621290544)],[(elt 2562582428849785621),(elt 1051983160756397089),(elt 15230736875557691825),(elt 2482478803049001234),(elt 9391770794593131877)]),([(elt 2177631964213069231),(elt 7559744154364000454),(elt 7062523652566259717),(elt 1656989382606048257),(elt 6773532962489987025)],[(elt 12402130276867574997),(elt 10272204551803499730),(elt 7424244457367655707),(elt 4179089978748399824),(elt 6574177261068616447)],[(elt 3945862262264039772),(elt 5248329962702789372),(elt 2041192325689853343),(elt 5579112134718081573),(elt 9078223867856727764)]),([(elt 12141216312405656547),(elt 11943146650979777174),(elt 9289527421279995067),(elt 14505220973726858551),(elt 9628393689737101981)],[(elt 10562035213570840138),(elt 15530659459162015169),(elt 15067612548712942977),(elt 1894630999207319422),(elt 7418924106422722167)],[(elt 973021377697843649),(elt 15236416118291898542),(elt 14160003536144186662),(elt 10926900161186805267),(elt 1779549728248785985)])]
private theorem uCP5:uA09=uA01.map (triMix (jet0.map (fun r=>shift r 2))):=by decide +kernel
private def uA02:List V:=[[(elt 8036694729105864888),(elt 10577048434216040959),(elt 10202380496672953475),(elt 6374050026289245839),(elt 10269603397301888629),(elt 11866297079886611072),(elt 8719282481795803324)],[(elt 17441746172001648983),(elt 4255360605425980387),(elt 17478372943547797813),(elt 10865284481888709816),(elt 1826217321461030003),(elt 3872051685977411243),(elt 4775203301904516362)],[(elt 392234199949876227),(elt 13112172110826972241),(elt 3745063377403715967),(elt 15301140824239767025),(elt 14963666541663660564),(elt 15011849760366039526),(elt 4428964454431489059)],[(elt 17907021382723488491),(elt 3005297113736609041),(elt 3773369901829136411),(elt 7168270507576135958),(elt 12306677395576185172),(elt 3644483802813812608),(elt 5185397006663111334)]]
private def uA1A:List Trip:=[([(elt 8036694729105864888),(elt 10577048434216040959),(elt 10202380496672953475),(elt 6374050026289245839),(elt 10269603397301888629)],[(elt 11866297079886611072),(elt 8719282481795803324),(elt 14209126735585893784),(elt 14557984896066041398),(elt 15156757631080042171)],[(elt 8622324997303161110),(elt 17628506713598294353),(elt 11676675411801517373),(elt 10670705840808247182),(elt 14938558766114924687)]),([(elt 17441746172001648983),(elt 4255360605425980387),(elt 17478372943547797813),(elt 10865284481888709816),(elt 1826217321461030003)],[(elt 3872051685977411243),(elt 4775203301904516362),(elt 7828401286336948354),(elt 5897449305480435924),(elt 231483532852314393)],[(elt 10679775380986999432),(elt 17982039779150744109),(elt 12834897677804518375),(elt 12159147326003957242),(elt 13332621616329317107)]),([(elt 392234199949876227),(elt 13112172110826972241),(elt 3745063377403715967),(elt 15301140824239767025),(elt 14963666541663660564)],[(elt 15011849760366039526),(elt 4428964454431489059),(elt 7992149284530749036),(elt 12255624854921514641),(elt 11745790328717881900)],[(elt 5546406390168360825),(elt 12646390039637256704),(elt 7825275381964676421),(elt 11293518226488792067),(elt 4012244689852210254)]),([(elt 17907021382723488491),(elt 3005297113736609041),(elt 3773369901829136411),(elt 7168270507576135958),(elt 12306677395576185172)],[(elt 3644483802813812608),(elt 5185397006663111334),(elt 5199541850003061400),(elt 17542875348704613076),(elt 11399498248358745340)],[(elt 5769828630481415370),(elt 1438436772954178417),(elt 9473518365774997924),(elt 10601950876403879864),(elt 34456835468255118)])]
private theorem uCP6:uA1A=uA02.map (triMix (jet0.map (fun r=>shift r 2))):=by decide +kernel
private def uA03:List V:=[[(elt 2443212534662651298),(elt 16132417351424178629),(elt 9877888652908319509),(elt 17074722251316490169),(elt 5500761801549928951),(elt 8867034403004654725),(elt 3554512109573184454)],[(elt 15619946323514572921),(elt 675616279476037506),(elt 5498947346113561030),(elt 12476532568664498649),(elt 14597482241061582574),(elt 17082495464219547755),(elt 12635107312375900886)],[(elt 11551567471336905113),(elt 17037105874406499509),(elt 2058485460250130757),(elt 6105348349422627661),(elt 6940099884065426581),(elt 11260468014940347353),(elt 5799844375631096399)],[(elt 4006254899528479584),(elt 2661979969975754760),(elt 11735458965535990393),(elt 12613606081240692090),(elt 17057195439991963184),(elt 2602799506073842463),(elt 1488194586216304258)]]
private def uA1B:List Trip:=[([(elt 2443212534662651298),(elt 16132417351424178629),(elt 9877888652908319509),(elt 17074722251316490169),(elt 5500761801549928951)],[(elt 8867034403004654725),(elt 3554512109573184454),(elt 16660031750063716256),(elt 8521385212366473738),(elt 12969865763114325147)],[(elt 14633646458930295713),(elt 2707899637449286848),(elt 972553411236702457),(elt 16311277650927419576),(elt 12266010405042258047)]),([(elt 15619946323514572921),(elt 675616279476037506),(elt 5498947346113561030),(elt 12476532568664498649),(elt 14597482241061582574)],[(elt 17082495464219547755),(elt 12635107312375900886),(elt 7172995780350483812),(elt 4886770814227569711),(elt 9696815928747946641)],[(elt 12245083704120840031),(elt 5615244870154212808),(elt 10903296228229503645),(elt 15447211663444199597),(elt 6694857385405759097)]),([(elt 11551567471336905113),(elt 17037105874406499509),(elt 2058485460250130757),(elt 6105348349422627661),(elt 6940099884065426581)],[(elt 11260468014940347353),(elt 5799844375631096399),(elt 2497666063428499103),(elt 10235843694146617313),(elt 12630984959215174118)],[(elt 1826973818465973562),(elt 7450133232113767205),(elt 7352573714027255434),(elt 10627792065353862292),(elt 13733514230386011959)]),([(elt 4006254899528479584),(elt 2661979969975754760),(elt 11735458965535990393),(elt 12613606081240692090),(elt 17057195439991963184)],[(elt 2602799506073842463),(elt 1488194586216304258),(elt 104960645447071483),(elt 10625943949760300244),(elt 8045972877482192436)],[(elt 17849728411242358423),(elt 4440441097928965040),(elt 15771186825205420101),(elt 2101964927917465418),(elt 12959577207386296664)])]
private theorem uCP7:uA1B=uA03.map (triMix (jet0.map (fun r=>shift r 2))):=by decide +kernel
private def uA04:List V:=[[(elt 14249965347559743809),(elt 11414815971749618074),(elt 1781984469574279202),(elt 13298222721272356347),(elt 10698545563748499951),(elt 10733842520713000944),(elt 14172472624764750673)],[(elt 18200027880143066376),(elt 6523744954997701396),(elt 17631487241433924076),(elt 15780552868122896797),(elt 16526246118778890776),(elt 8868683350194623623),(elt 17443598660231864776)],[(elt 805063014022998392),(elt 14176208260858442952),(elt 3719325287250003938),(elt 11556883052411316922),(elt 652347946126612848),(elt 3995599022942149340),(elt 9584299711498164921)],[(elt 2590205144175932013),(elt 18244044212587479239),(elt 7715401822161600589),(elt 6541831433369781986),(elt 5375225774131809599),(elt 16518687281544157072),(elt 9278291009689172010)]]
private def uA1C:List Trip:=[([(elt 14249965347559743809),(elt 11414815971749618074),(elt 1781984469574279202),(elt 13298222721272356347),(elt 10698545563748499951)],[(elt 10733842520713000944),(elt 14172472624764750673),(elt 11208389135468649845),(elt 7661076807882760095),(elt 12211873154226844990)],[(elt 17161125015350135967),(elt 17461402867932978263),(elt 7196309643280804489),(elt 13987714274237232729),(elt 16085888217299603156)]),([(elt 18200027880143066376),(elt 6523744954997701396),(elt 17631487241433924076),(elt 15780552868122896797),(elt 16526246118778890776)],[(elt 8868683350194623623),(elt 17443598660231864776),(elt 14964240571975957567),(elt 2593078630182922497),(elt 10170507967311206929)],[(elt 1902322619240552500),(elt 16887676228289023498),(elt 9726721274574955038),(elt 1975822618733291),(elt 11550397199389779217)]),([(elt 805063014022998392),(elt 14176208260858442952),(elt 3719325287250003938),(elt 11556883052411316922),(elt 652347946126612848)],[(elt 3995599022942149340),(elt 9584299711498164921),(elt 10981582976911483686),(elt 18128485031961769112),(elt 15188301079861970224)],[(elt 2513831062397108149),(elt 15354200972041261557),(elt 17127205334521803356),(elt 5882690030485036813),(elt 1180226444077417338)]),([(elt 2590205144175932013),(elt 18244044212587479239),(elt 7715401822161600589),(elt 6541831433369781986),(elt 5375225774131809599)],[(elt 16518687281544157072),(elt 9278291009689172010),(elt 4632989810955836603),(elt 12369571686530499059),(elt 3782318637027380274)],[(elt 7397436100518032755),(elt 12203588713587182723),(elt 7451403688483880443),(elt 10337392404074611095),(elt 1915026895112732180)])]
private theorem uCP8:uA1C=uA04.map (triMix (jet0.map (fun r=>shift r 2))):=by decide +kernel
private def uA1D:List V:=uA0x++uA0y++uA0z++uA00++uA01++uA02++uA03++uA04
private def jet0x2:List Trip:=uA05++uA06++uA07++uA08++uA09++uA1A++uA1B++uA1C
private theorem uCP0:jet0x2=uA1D.map (triMix (jet0.map (fun r=>shift r 2))):=by
 simp only [jet0x2,uA1D,List.map_append,uCP1,uCP2,uCP3,uCP4,uCP5,uCP6,uCP7,uCP8]
private def uA1E:List V:=[[(elt 891852437221418140),(elt 7934734422660347339),(elt 2638897513810232477),(elt 4704667060573588396),(elt 10934027216125139869),0,0],[(elt 13224015328185706775),(elt 9696330603716971198),(elt 560171860218562428),(elt 9794574598094232770),(elt 14250234611680348457),0,0],[(elt 14035955129601339920),(elt 9832936380867578273),(elt 16235433635698925815),(elt 12713035553370070739),(elt 1955968916816439106),0,0],[(elt 2922551067836278410),(elt 7534002396084651729),(elt 12653374583694146947),(elt 4239233176015402965),(elt 11561207328408346942),0,0]]
private def uA1N:List Trip:=[([(elt 891852437221418140),(elt 7934734422660347339),(elt 2638897513810232477),(elt 4704667060573588396),(elt 10934027216125139869)],[0,0,0,0,0],[(elt 6176413890319577924),(elt 7310255656859485664),(elt 5726079974881249279),(elt 10014802913260073898),(elt 3091897706312264270)]),([(elt 13224015328185706775),(elt 9696330603716971198),(elt 560171860218562428),(elt 9794574598094232770),(elt 14250234611680348457)],[0,0,0,0,0],[(elt 1262833281513947880),(elt 10750387756176636049),(elt 12377072284860060168),(elt 12583586316732631856),(elt 2843341088513479103)]),([(elt 14035955129601339920),(elt 9832936380867578273),(elt 16235433635698925815),(elt 12713035553370070739),(elt 1955968916816439106)],[0,0,0,0,0],[(elt 472098873798702215),(elt 17512036911539104994),(elt 15549183336070230288),(elt 12094429601269582105),(elt 5763924175091735101)]),([(elt 2922551067836278410),(elt 7534002396084651729),(elt 12653374583694146947),(elt 4239233176015402965),(elt 11561207328408346942)],[0,0,0,0,0],[(elt 17004041138915646759),(elt 2890733333737789094),(elt 11884561613120020552),(elt 5337915615619697670),(elt 6026642615828181597)])]
private theorem uCQA:uA1N=uA1E.map (triMix (jet0.map (fun r=>shift r 3))):=by decide +kernel
private def uA1F:List V:=[[(elt 5257784690761123468),(elt 15221189442501365726),(elt 11306661994619195402),(elt 7903270592936394138),(elt 12338038616784410441),(elt 14687354913218093013),(elt 18061929708426458800)],[(elt 7014186750256860015),(elt 17893577579202809827),(elt 15297061457820972858),(elt 11392481914510321393),(elt 10455974456943654881),(elt 8135333933033330527),(elt 17921328219450251502)],[(elt 3166104579912747055),(elt 18207929626556937279),(elt 7413179838491567239),(elt 5476866086054395824),(elt 6106719834548135749),(elt 7387966686585172984),(elt 13538256802682030550)],[(elt 1716797663166344238),(elt 397539575890494941),(elt 8247665898981707257),(elt 3574649343837160196),(elt 7693960330623076466),(elt 7372559126693711511),(elt 7745611880333991769)]]
private def uA1O:List Trip:=[([(elt 5257784690761123468),(elt 15221189442501365726),(elt 11306661994619195402),(elt 7903270592936394138),(elt 12338038616784410441)],[(elt 14687354913218093013),(elt 18061929708426458800),(elt 12380816696468191438),(elt 9974754324117607999),(elt 4251179691133207711)],[(elt 12984505181004324979),(elt 14338470328788737806),(elt 15188385068901379787),(elt 1216059311264085943),(elt 9580893822168868871)]),([(elt 7014186750256860015),(elt 17893577579202809827),(elt 15297061457820972858),(elt 11392481914510321393),(elt 10455974456943654881)],[(elt 8135333933033330527),(elt 17921328219450251502),(elt 6790753155743775563),(elt 11994690482267858131),(elt 12790440955260852055)],[(elt 1343557819278842253),(elt 1564578149333123155),(elt 820738010639089566),(elt 11030664681043730304),(elt 13379115438659875593)]),([(elt 3166104579912747055),(elt 18207929626556937279),(elt 7413179838491567239),(elt 5476866086054395824),(elt 6106719834548135749)],[(elt 7387966686585172984),(elt 13538256802682030550),(elt 7154671204288696231),(elt 7772019241477232608),(elt 11492659844706810638)],[(elt 11247123480295071724),(elt 14171533837888577299),(elt 11278694125094107407),(elt 3179903978199472655),(elt 1233496892473287264)]),([(elt 1716797663166344238),(elt 397539575890494941),(elt 8247665898981707257),(elt 3574649343837160196),(elt 7693960330623076466)],[(elt 7372559126693711511),(elt 7745611880333991769),(elt 4347341723356313993),(elt 14649429006847410624),(elt 12186453020238681469)],[(elt 6372219810126602835),(elt 17854476466856600423),(elt 6992814570186772559),(elt 3696073127899568602),(elt 4088200404781541596)])]
private theorem uCQB:uA1O=uA1F.map (triMix (jet0.map (fun r=>shift r 3))):=by decide +kernel
private def uA1G:List V:=[[(elt 6175077935404059714),(elt 16708725135651493405),(elt 1402036819088758851),(elt 6551301955162930695),(elt 1439592111180566621),(elt 3720418502644343862),(elt 1811696484698437112)],[(elt 12115763444581547069),(elt 17015647726538771260),(elt 5722956483496356780),(elt 12668969612446723905),(elt 1298631743505309453),(elt 10258966921245659644),(elt 11020392655222712264)],[(elt 18278258377449390654),(elt 3663529793335782742),(elt 16295090518450276479),(elt 7067922462232016086),(elt 3754726495770490248),(elt 2998287377165525765),(elt 3225257154526713467)],[(elt 17086279599395489262),(elt 9314443793280025138),(elt 6349110768513607522),(elt 5590126127227946156),(elt 12891822442500061957),(elt 17222934079546993173),(elt 5566595115428060481)]]
private def uA1P:List Trip:=[([(elt 6175077935404059714),(elt 16708725135651493405),(elt 1402036819088758851),(elt 6551301955162930695),(elt 1439592111180566621)],[(elt 3720418502644343862),(elt 1811696484698437112),(elt 17161508559047567314),(elt 15336153411902083928),(elt 1269741366140485943)],[(elt 6768386543774341412),(elt 5149592794223396271),(elt 12231373346290472311),(elt 15997785121125384903),(elt 8632873462895400540)]),([(elt 12115763444581547069),(elt 17015647726538771260),(elt 5722956483496356780),(elt 12668969612446723905),(elt 1298631743505309453)],[(elt 10258966921245659644),(elt 11020392655222712264),(elt 7625830870383990470),(elt 10000689892484771993),(elt 2017950409288124063)],[(elt 9931554244161644800),(elt 754076117634056559),(elt 16605906354152155056),(elt 11971606762136936287),(elt 14541075194427024873)]),([(elt 18278258377449390654),(elt 3663529793335782742),(elt 16295090518450276479),(elt 7067922462232016086),(elt 3754726495770490248)],[(elt 2998287377165525765),(elt 3225257154526713467),(elt 13820776355810350809),(elt 16516664495075243371),(elt 7770728748615767239)],[(elt 508016554910464453),(elt 15575306844993540448),(elt 8438744863948953880),(elt 17936999460645105030),(elt 5218126321208387914)]),([(elt 17086279599395489262),(elt 9314443793280025138),(elt 6349110768513607522),(elt 5590126127227946156),(elt 12891822442500061957)],[(elt 17222934079546993173),(elt 5566595115428060481),(elt 15534792652235184415),(elt 3789591702890735283),(elt 9304029848430169088)],[(elt 5190853059634905458),(elt 6534604182160609912),(elt 15187222822627615447),(elt 15987019836981836221),(elt 4795662122324175027)])]
private theorem uCQC:uA1P=uA1G.map (triMix (jet0.map (fun r=>shift r 3))):=by decide +kernel
private def uA1H:List V:=[[(elt 529230050925610469),(elt 15871861657141677207),(elt 6087354421461930728),(elt 15313314369954094794),(elt 8590229460199389300),(elt 7575795798927114270),(elt 2518773437452468216)],[(elt 17439810847270312818),(elt 15676542760736728786),(elt 17053597883293196174),(elt 12950830668707320025),(elt 6274562791494169519),(elt 18390609403631439155),(elt 6270982724395149573)],[(elt 14253345829175195571),(elt 6287624021213044450),(elt 17961780579670190121),(elt 2375894947711943832),(elt 8712480925721392902),(elt 8014552604115307761),(elt 371230320141256820)],[(elt 11834837928765144877),(elt 14639753048361431691),(elt 18289005459127388214),(elt 11366411963546652667),(elt 7566597252953812774),(elt 6596385244979731054),(elt 7697500666161198657)]]
private def uA1Q:List Trip:=[([(elt 529230050925610469),(elt 15871861657141677207),(elt 6087354421461930728),(elt 15313314369954094794),(elt 8590229460199389300)],[(elt 7575795798927114270),(elt 2518773437452468216),(elt 296894165698684043),(elt 2740391263199568205),(elt 17998962799829175181)],[(elt 17297074239415915081),(elt 6069108591656507132),(elt 7329356210495213582),(elt 10821626425118392494),(elt 3518205036892761890)]),([(elt 17439810847270312818),(elt 15676542760736728786),(elt 17053597883293196174),(elt 12950830668707320025),(elt 6274562791494169519)],[(elt 18390609403631439155),(elt 6270982724395149573),(elt 6596891932549481159),(elt 11638549825004559975),(elt 267646336744977698)],[(elt 11137502317472092668),(elt 5592588744787209156),(elt 5304905619478019227),(elt 16844893563128555126),(elt 11632851838289540347)]),([(elt 14253345829175195571),(elt 6287624021213044450),(elt 17961780579670190121),(elt 2375894947711943832),(elt 8712480925721392902)],[(elt 8014552604115307761),(elt 371230320141256820),(elt 4528933988902988522),(elt 3119406650358583959),(elt 13922037941904927110)],[(elt 15548296717090164983),(elt 2501132979670531395),(elt 12462249413601862218),(elt 6649027407489505010),(elt 13806547168693016607)]),([(elt 11834837928765144877),(elt 14639753048361431691),(elt 18289005459127388214),(elt 11366411963546652667),(elt 7566597252953812774)],[(elt 6596385244979731054),(elt 7697500666161198657),(elt 8635567912308278152),(elt 6811292904583358827),(elt 4467413692322217563)],[(elt 14955943237802476785),(elt 10611241276588336495),(elt 13141251541347576179),(elt 8383060495346147400),(elt 17252802984988208382)])]
private theorem uCQD:uA1Q=uA1H.map (triMix (jet0.map (fun r=>shift r 3))):=by decide +kernel
private def uA1I:List V:=[[(elt 10899291829767264530),(elt 5684442614867513130),(elt 16946405389082380856),(elt 12656037560757087968),(elt 1332311238450582653),(elt 15080568627759625768),(elt 12899883108816843671)],[(elt 17326204447863372168),(elt 15534350474938299072),(elt 15213350151832857232),(elt 11715468427411564931),(elt 13534438937097942525),(elt 1090701846354137338),(elt 8962746009346517701)],[(elt 7341779078105893715),(elt 11104602685867853829),(elt 5226150671722584394),(elt 11030640312775359795),(elt 5522220200325184376),(elt 12130870485122838861),(elt 9266670929363773333)],[(elt 7848156617736234110),(elt 10400448684229887305),(elt 6837799085930162005),(elt 14616047807228234418),(elt 71658752848791598),(elt 10128767238270447187),(elt 18293459094070240604)]]
private def uA1R:List Trip:=[([(elt 10899291829767264530),(elt 5684442614867513130),(elt 16946405389082380856),(elt 12656037560757087968),(elt 1332311238450582653)],[(elt 15080568627759625768),(elt 12899883108816843671),(elt 16179598360190580288),(elt 14307276053008947796),(elt 3397159907184444570)],[(elt 9973557500414263220),(elt 8470007200757898636),(elt 13201043882989525539),(elt 6309856149305521286),(elt 7709023230204199454)]),([(elt 17326204447863372168),(elt 15534350474938299072),(elt 15213350151832857232),(elt 11715468427411564931),(elt 13534438937097942525)],[(elt 1090701846354137338),(elt 8962746009346517701),(elt 13764720529880534346),(elt 7340606471340913002),(elt 4977198529842815054)],[(elt 420738192115052193),(elt 14932979133940882685),(elt 13915755078116744011),(elt 10115901961111188736),(elt 15794717394618004936)]),([(elt 7341779078105893715),(elt 11104602685867853829),(elt 5226150671722584394),(elt 11030640312775359795),(elt 5522220200325184376)],[(elt 12130870485122838861),(elt 9266670929363773333),(elt 3649630831713835974),(elt 13564781786747493758),(elt 5991406938415157477)],[(elt 13477225563316155437),(elt 11035333180840836205),(elt 11265532466356362676),(elt 4983341907394662711),(elt 12807107186118156757)]),([(elt 7848156617736234110),(elt 10400448684229887305),(elt 6837799085930162005),(elt 14616047807228234418),(elt 71658752848791598)],[(elt 10128767238270447187),(elt 18293459094070240604),(elt 10148253817704845845),(elt 15405156076658310094),(elt 6094594121795252885)],[(elt 8236485576681437476),(elt 7781566471874684267),(elt 8955709817764388126),(elt 1257359935763584046),(elt 9130498122837533964)])]
private theorem uCQE:uA1R=uA1I.map (triMix (jet0.map (fun r=>shift r 3))):=by decide +kernel
private def uA1J:List V:=[[(elt 14963116213298186483),(elt 2323339554674883488),(elt 17190224968022165923),(elt 8541615300903625718),(elt 5022264615703920068),(elt 8938825734356269158),(elt 8660819184476605864)],[(elt 26685900706843288),(elt 11113944703471279803),(elt 13635114470668005777),(elt 477731029360817980),(elt 5633381436485077671),(elt 11624684394631252559),(elt 5247306233567571772)],[(elt 2211147901177396567),(elt 8747561711573752022),(elt 16818866717908628922),(elt 13285996136065969044),(elt 784610525604492574),(elt 8125205987632743677),(elt 16105668274903853513)],[(elt 3458932584005249640),(elt 9713740326390363411),(elt 53779816776473885),(elt 17888348545380745041),(elt 15985013415154861554),(elt 11109915768924436034),(elt 6139611744138725232)]]
private def uA1S:List Trip:=[([(elt 14963116213298186483),(elt 2323339554674883488),(elt 17190224968022165923),(elt 8541615300903625718),(elt 5022264615703920068)],[(elt 8938825734356269158),(elt 8660819184476605864),(elt 2640244832475357070),(elt 14791102392344821604),(elt 14212424282371552281)],[(elt 14124183565520695710),(elt 12400492881258682840),(elt 2033867053756498476),(elt 4865416365848500837),(elt 14371276329837674523)]),([(elt 26685900706843288),(elt 11113944703471279803),(elt 13635114470668005777),(elt 477731029360817980),(elt 5633381436485077671)],[(elt 11624684394631252559),(elt 5247306233567571772),(elt 297997445007295552),(elt 16934281631281086880),(elt 11014058326818532963)],[(elt 15970993009579550640),(elt 12966414511433821497),(elt 2865041616978264307),(elt 11528702168644407339),(elt 13553996789742524908)]),([(elt 2211147901177396567),(elt 8747561711573752022),(elt 16818866717908628922),(elt 13285996136065969044),(elt 784610525604492574)],[(elt 8125205987632743677),(elt 16105668274903853513),(elt 14289513831937705),(elt 12884417997787878342),(elt 6964985645975769087)],[(elt 7523546985559014229),(elt 14347315627445311511),(elt 17460796971083278342),(elt 4098960925941304956),(elt 5620563715489865148)]),([(elt 3458932584005249640),(elt 9713740326390363411),(elt 53779816776473885),(elt 17888348545380745041),(elt 15985013415154861554)],[(elt 11109915768924436034),(elt 6139611744138725232),(elt 17284804914492062038),(elt 1194921546452607421),(elt 13683141492475671078)],[(elt 12491749821917913999),(elt 6820292466706768714),(elt 17544309088248443212),(elt 11389429748706384045),(elt 14889680141984427986)])]
private theorem uCQF:uA1S=uA1J.map (triMix (jet0.map (fun r=>shift r 3))):=by decide +kernel
private def uA1K:List V:=[[(elt 16475395447286546510),(elt 6627209470175001872),(elt 188562946727766062),(elt 2656194200961731633),(elt 6622480964835981475),(elt 7024450404423245410),(elt 4464651158178520926)],[(elt 16624725039272671957),(elt 17394677549098967801),(elt 13845162457190543324),(elt 7320238118892827369),(elt 92439053419108787),(elt 17819238161173558257),(elt 16648508333944329554)],[(elt 4436088200768475481),(elt 3021069051686297202),(elt 5880691779539940907),(elt 4991686764962854775),(elt 863927284097806483),(elt 6049789287784204419),(elt 4393916923239743077)],[(elt 17716408740863490986),(elt 15308052907371344145),(elt 574025237397561385),(elt 14432725015821618113),(elt 8546447304160534437),(elt 15941720270526056712),(elt 12037544865343024238)]]
private def uA1T:List Trip:=[([(elt 16475395447286546510),(elt 6627209470175001872),(elt 188562946727766062),(elt 2656194200961731633),(elt 6622480964835981475)],[(elt 7024450404423245410),(elt 4464651158178520926),(elt 11173772957151577422),(elt 8715332628907639579),(elt 11631237615073569767)],[(elt 13528476610073378626),(elt 15929017773199848033),(elt 13189954807352761059),(elt 9397088603797061915),(elt 135511535801063126)]),([(elt 16624725039272671957),(elt 17394677549098967801),(elt 13845162457190543324),(elt 7320238118892827369),(elt 92439053419108787)],[(elt 17819238161173558257),(elt 16648508333944329554),(elt 3137490854572418954),(elt 7443429942132342193),(elt 14647946603342457043)],[(elt 16211274870866819931),(elt 9361613430070633599),(elt 12157434440384459963),(elt 3811086875705523707),(elt 131315512235585688)]),([(elt 4436088200768475481),(elt 3021069051686297202),(elt 5880691779539940907),(elt 4991686764962854775),(elt 863927284097806483)],[(elt 6049789287784204419),(elt 4393916923239743077),(elt 6163064830074972692),(elt 2572152832524024166),(elt 14574798757662929511)],[(elt 8535259165793968518),(elt 859474535951314061),(elt 8082076849579084568),(elt 5060288882712203519),(elt 3620770781576179876)]),([(elt 17716408740863490986),(elt 15308052907371344145),(elt 574025237397561385),(elt 14432725015821618113),(elt 8546447304160534437)],[(elt 15941720270526056712),(elt 12037544865343024238),(elt 5814566753525918538),(elt 3151758924099919279),(elt 6102051829564334589)],[(elt 14545085098885718206),(elt 15156400413326178491),(elt 8228308736987110753),(elt 7171333847198359861),(elt 12608055486316451406)])]
private theorem uCQG:uA1T=uA1K.map (triMix (jet0.map (fun r=>shift r 3))):=by decide +kernel
private def uA1L:List V:=[[(elt 7814951098053974372),(elt 16308620488179947811),(elt 3570350204760521900),(elt 3740385728786849027),(elt 11745642377100321337),(elt 4412299341110015530),(elt 6157467031334165297)],[(elt 2659050532123694913),(elt 10785790791953591740),(elt 12612695141943408525),(elt 5171346897403041842),(elt 10325407939602562653),(elt 7024090685157065088),(elt 13650144869476524728)],[(elt 8621029556546059567),(elt 9391844355529103128),(elt 16821255359748216209),(elt 13642697673503024160),(elt 3932698300711238855),(elt 5168549198836256583),(elt 14206632879571189262)],[(elt 1144608556853148674),(elt 4562434409026416186),(elt 2535392373489879167),(elt 6757584646273892474),(elt 11003688137495721855),(elt 13958459725583988115),(elt 8734382844451758316)]]
private def uA1U:List Trip:=[([(elt 7814951098053974372),(elt 16308620488179947811),(elt 3570350204760521900),(elt 3740385728786849027),(elt 11745642377100321337)],[(elt 4412299341110015530),(elt 6157467031334165297),(elt 7871788081627346547),(elt 11732161408123485853),(elt 13102692534170928979)],[(elt 53001809230115661),(elt 14938811961053897392),(elt 5685763305254452655),(elt 6554789445247959412),(elt 2008428213241191787)]),([(elt 2659050532123694913),(elt 10785790791953591740),(elt 12612695141943408525),(elt 5171346897403041842),(elt 10325407939602562653)],[(elt 7024090685157065088),(elt 13650144869476524728),(elt 7942970528868368035),(elt 9702419994127776918),(elt 14342322617423298524)],[(elt 11632603563191502945),(elt 14964099943291955805),(elt 2133342785829751743),(elt 12597320458931460395),(elt 14231973732700496765)]),([(elt 8621029556546059567),(elt 9391844355529103128),(elt 16821255359748216209),(elt 13642697673503024160),(elt 3932698300711238855)],[(elt 5168549198836256583),(elt 14206632879571189262),(elt 319144297907165409),(elt 1911652613769041693),(elt 5697817674273161656)],[(elt 14178688784148464391),(elt 5014362777824799465),(elt 5011415569593850042),(elt 332274735539205937),(elt 8018366332733394401)]),([(elt 1144608556853148674),(elt 4562434409026416186),(elt 2535392373489879167),(elt 6757584646273892474),(elt 11003688137495721855)],[(elt 13958459725583988115),(elt 8734382844451758316),(elt 1977656634171600644),(elt 4220774492293254970),(elt 2654068268798163077)],[(elt 15001771652174356310),(elt 7747883144695441890),(elt 9207552868839094995),(elt 5385089637620974358),(elt 16722342752344433768)])]
private theorem uCQH:uA1U=uA1L.map (triMix (jet0.map (fun r=>shift r 3))):=by decide +kernel
private def uA1M:List V:=[[(elt 18346591760646108379),(elt 15073003823193093607),(elt 13016251310911171820),(elt 1426909614764370276),(elt 670294895386661556),(elt 3880343752759824582),(elt 11510785421521444152)],[(elt 15468372396612490843),(elt 16400437535628888791),(elt 12469865862907936190),(elt 7362842003986147496),(elt 3637596494267555266),(elt 4055061301420858411),(elt 3209914118742368629)]]
private def uA1V:List Trip:=[([(elt 18346591760646108379),(elt 15073003823193093607),(elt 13016251310911171820),(elt 1426909614764370276),(elt 670294895386661556)],[(elt 3880343752759824582),(elt 11510785421521444152),(elt 7988212881373913631),(elt 4841469893324778194),(elt 15293695969613398380)],[(elt 11914950311276253656),(elt 10269926062854267557),(elt 3686746296942604294),(elt 16482566744527122768),(elt 2725005287225137859)]),([(elt 15468372396612490843),(elt 16400437535628888791),(elt 12469865862907936190),(elt 7362842003986147496),(elt 3637596494267555266)],[(elt 4055061301420858411),(elt 3209914118742368629),(elt 14832937668165184279),(elt 7807816499845037712),(elt 2657882758704318096)],[(elt 6624821338155170026),(elt 9638237094123993326),(elt 16824791147572369075),(elt 7522688078309742848),(elt 14168382198302413850)])]
private theorem uCQI:uA1V=uA1M.map (triMix (jet0.map (fun r=>shift r 3))):=by decide +kernel
private def uA1W:List V:=uA1E++uA1F++uA1G++uA1H++uA1I++uA1J++uA1K++uA1L++uA1M
private def jet0x3:List Trip:=uA1N++uA1O++uA1P++uA1Q++uA1R++uA1S++uA1T++uA1U++uA1V
private theorem uCP9:jet0x3=uA1W.map (triMix (jet0.map (fun r=>shift r 3))):=by
 simp only [jet0x3,uA1W,List.map_append,uCQA,uCQB,uCQC,uCQD,uCQE,uCQF,uCQG,uCQH,uCQI]
private def uA1X:List V:=[[],[],[],[]]
private def uA1g:List Trip:=[([],[],[]),([],[],[]),([],[],[]),([],[],[])]
private theorem uCQK:uA1g=uA1X.map (triMix (jet0.map (fun r=>shift r 4))):=by decide +kernel
private def uA1Y:List V:=[[],[],[],[]]
private def uA1h:List Trip:=[([],[],[]),([],[],[]),([],[],[]),([],[],[])]
private theorem uCQL:uA1h=uA1Y.map (triMix (jet0.map (fun r=>shift r 4))):=by decide +kernel
private def uA1Z:List V:=[[(elt 14425260352979537371),(elt 2548806476663552901),(elt 13967679179564049124),(elt 4670189003612000233),(elt 928980180149808726),(elt 6176413890319577924),(elt 7310255656859485664)],[(elt 86415623083412049),(elt 855790595114285160),(elt 16773729286625120739),(elt 9699515471721683936),(elt 8573823847859634369),(elt 1262833281513947880),(elt 10750387756176636049)],[(elt 7158271641651619894),(elt 3815272328621683128),(elt 2078730877856688093),(elt 17847785578901074927),(elt 9046064311355431200),(elt 472098873798702215),(elt 17512036911539104994)],[(elt 7978180295491949689),(elt 9271905731122022764),(elt 9163391019066586484),(elt 3347210250668732779),(elt 13064293923615336100),(elt 17004041138915646759),(elt 2890733333737789094)]]
private def uA1i:List Trip:=[([(elt 14425260352979537371),(elt 2548806476663552901),(elt 13967679179564049124),(elt 4670189003612000233),(elt 928980180149808726)],[(elt 6176413890319577924),(elt 7310255656859485664),(elt 5726079974881249279),(elt 10014802913260073898),(elt 3091897706312264270)],[(elt 8330352630601544866),(elt 8520909824976898485),(elt 4089706092292389127),(elt 13523234412364709289),(elt 11296126437913827610)]),([(elt 86415623083412049),(elt 855790595114285160),(elt 16773729286625120739),(elt 9699515471721683936),(elt 8573823847859634369)],[(elt 1262833281513947880),(elt 10750387756176636049),(elt 12377072284860060168),(elt 12583586316732631856),(elt 2843341088513479103)],[(elt 12355480440174272782),(elt 14743926617076607931),(elt 11111305536927602438),(elt 3670232911805574578),(elt 9033535405151136470)]),([(elt 7158271641651619894),(elt 3815272328621683128),(elt 2078730877856688093),(elt 17847785578901074927),(elt 9046064311355431200)],[(elt 472098873798702215),(elt 17512036911539104994),(elt 15549183336070230288),(elt 12094429601269582105),(elt 5763924175091735101)],[(elt 11368778603182054982),(elt 18389046883295822884),(elt 13673116244027277010),(elt 13565234926582760302),(elt 229062137609304711)]),([(elt 7978180295491949689),(elt 9271905731122022764),(elt 9163391019066586484),(elt 3347210250668732779),(elt 13064293923615336100)],[(elt 17004041138915646759),(elt 2890733333737789094),(elt 11884561613120020552),(elt 5337915615619697670),(elt 6026642615828181597)],[(elt 11753075588857619089),(elt 14964317669247982019),(elt 1770148862929281681),(elt 8085837955514576971),(elt 5657268170925489686)])]
private theorem uCQM:uA1i=uA1Z.map (triMix (jet0.map (fun r=>shift r 4))):=by decide +kernel
private def uA1a:List V:=[[(elt 5245373170791374951),(elt 6836318207511619683),(elt 6687714684125202578),(elt 5680277162025765407),(elt 17623300461935927181),(elt 12984505181004324979),(elt 14338470328788737806)],[(elt 17145411143681880890),(elt 17075361906765712695),(elt 12255066236090696770),(elt 4747101090770119776),(elt 2001010952838882774),(elt 1343557819278842253),(elt 1564578149333123155)],[(elt 16008385345222570489),(elt 3911512037151005730),(elt 12792322968433542311),(elt 3147306689691914763),(elt 5329373882970177579),(elt 11247123480295071724),(elt 14171533837888577299)],[(elt 16866083598266932241),(elt 14523569637254663579),(elt 12017516360275185088),(elt 8347177543076703576),(elt 8177845727252666244),(elt 6372219810126602835),(elt 17854476466856600423)]]
private def uA1j:List Trip:=[([(elt 5245373170791374951),(elt 6836318207511619683),(elt 6687714684125202578),(elt 5680277162025765407),(elt 17623300461935927181)],[(elt 12984505181004324979),(elt 14338470328788737806),(elt 15188385068901379787),(elt 1216059311264085943),(elt 9580893822168868871)],[(elt 13381047962363686027),(elt 9590267645535462720),(elt 11983723300708109294),(elt 7556602494203066245),(elt 4701295953173401326)]),([(elt 17145411143681880890),(elt 17075361906765712695),(elt 12255066236090696770),(elt 4747101090770119776),(elt 2001010952838882774)],[(elt 1343557819278842253),(elt 1564578149333123155),(elt 820738010639089566),(elt 11030664681043730304),(elt 13379115438659875593)],[(elt 8812228705827901724),(elt 11820611808197983231),(elt 10818278783258702838),(elt 342385236487863428),(elt 8856914387073361068)]),([(elt 16008385345222570489),(elt 3911512037151005730),(elt 12792322968433542311),(elt 3147306689691914763),(elt 5329373882970177579)],[(elt 11247123480295071724),(elt 14171533837888577299),(elt 11278694125094107407),(elt 3179903978199472655),(elt 1233496892473287264)],[(elt 11945597099231895343),(elt 10765750240343869304),(elt 10699399573492335315),(elt 2352118099511088046),(elt 9052146067357964205)]),([(elt 16866083598266932241),(elt 14523569637254663579),(elt 12017516360275185088),(elt 8347177543076703576),(elt 8177845727252666244)],[(elt 6372219810126602835),(elt 17854476466856600423),(elt 6992814570186772559),(elt 3696073127899568602),(elt 4088200404781541596)],[(elt 12815509483799072513),(elt 1464987692800462068),(elt 6349596061157660111),(elt 4605002802127602170),(elt 17963537312904738681)])]
private theorem uCQN:uA1j=uA1a.map (triMix (jet0.map (fun r=>shift r 4))):=by decide +kernel
private def uA1b:List V:=[[(elt 7748149176782531918),(elt 3222354507355356904),(elt 1201385207478369587),(elt 10151980002096825327),(elt 2559620939161880994),(elt 6768386543774341412),(elt 5149592794223396271)],[(elt 3235359601731224967),(elt 16546389072257171279),(elt 17169263510679658341),(elt 17708070286010546729),(elt 6704396774563637654),(elt 9931554244161644800),(elt 754076117634056559)],[(elt 8453232112862673943),(elt 5453757451101237769),(elt 17901814865905475162),(elt 14409351334143969262),(elt 6272869146806734129),(elt 508016554910464453),(elt 15575306844993540448)],[(elt 912683219422785661),(elt 12879286031813240621),(elt 10520133209393235704),(elt 2295399956063072274),(elt 5457658344409495285),(elt 5190853059634905458),(elt 6534604182160609912)]]
private def uA1k:List Trip:=[([(elt 7748149176782531918),(elt 3222354507355356904),(elt 1201385207478369587),(elt 10151980002096825327),(elt 2559620939161880994)],[(elt 6768386543774341412),(elt 5149592794223396271),(elt 12231373346290472311),(elt 15997785121125384903),(elt 8632873462895400540)],[(elt 4382777107350544919),(elt 9089546884152560167),(elt 10957184978016651033),(elt 11659170367329450502),(elt 5175679804946326141)]),([(elt 3235359601731224967),(elt 16546389072257171279),(elt 17169263510679658341),(elt 17708070286010546729),(elt 6704396774563637654)],[(elt 9931554244161644800),(elt 754076117634056559),(elt 16605906354152155056),(elt 11971606762136936287),(elt 14541075194427024873)],[(elt 10302182032642937975),(elt 9956086179811209079),(elt 1740431408210637048),(elt 12416558046324871436),(elt 17900006228646420668)]),([(elt 8453232112862673943),(elt 5453757451101237769),(elt 17901814865905475162),(elt 14409351334143969262),(elt 6272869146806734129)],[(elt 508016554910464453),(elt 15575306844993540448),(elt 8438744863948953880),(elt 17936999460645105030),(elt 5218126321208387914)],[(elt 14855133900773231537),(elt 6510561292222624216),(elt 7677823213183929614),(elt 18277957803975630174),(elt 17722534553999906488)]),([(elt 912683219422785661),(elt 12879286031813240621),(elt 10520133209393235704),(elt 2295399956063072274),(elt 5457658344409495285)],[(elt 5190853059634905458),(elt 6534604182160609912),(elt 15187222822627615447),(elt 15987019836981836221),(elt 4795662122324175027)],[(elt 1541735234511578791),(elt 7804303406614881767),(elt 16630893732969310327),(elt 493143505007843501),(elt 15363433905287735694)])]
private theorem uCQO:uA1k=uA1b.map (triMix (jet0.map (fun r=>shift r 4))):=by decide +kernel
private def uA1c:List V:=[[(elt 9394861073786698091),(elt 3101613821607439849),(elt 1720431420722041160),(elt 8193315938712738778),(elt 17086511662482269654),(elt 17297074239415915081),(elt 6069108591656507132)],[(elt 9422431992936005978),(elt 5065221558145846045),(elt 15527498262900467185),(elt 14515433916015489202),(elt 1913905005705769734),(elt 11137502317472092668),(elt 5592588744787209156)],[(elt 5044034991271710113),(elt 10905189136090297141),(elt 2044917525544203062),(elt 18420383328876796387),(elt 2113539562021462315),(elt 15548296717090164983),(elt 2501132979670531395)],[(elt 10929818819501948803),(elt 9675658214592980958),(elt 3124801381100127344),(elt 9741588486090528686),(elt 11913837116653756007),(elt 14955943237802476785),(elt 10611241276588336495)]]
private def uA1l:List Trip:=[([(elt 9394861073786698091),(elt 3101613821607439849),(elt 1720431420722041160),(elt 8193315938712738778),(elt 17086511662482269654)],[(elt 17297074239415915081),(elt 6069108591656507132),(elt 7329356210495213582),(elt 10821626425118392494),(elt 3518205036892761890)],[(elt 11669635472641953771),(elt 6577631452161310424),(elt 1871186604162767164),(elt 9849885730128747969),(elt 16292488774546170005)]),([(elt 9422431992936005978),(elt 5065221558145846045),(elt 15527498262900467185),(elt 14515433916015489202),(elt 1913905005705769734)],[(elt 11137502317472092668),(elt 5592588744787209156),(elt 5304905619478019227),(elt 16844893563128555126),(elt 11632851838289540347)],[(elt 8550981875573509782),(elt 2858337464081818786),(elt 1354320643661376976),(elt 9896485743924246057),(elt 12904055389388782172)]),([(elt 5044034991271710113),(elt 10905189136090297141),(elt 2044917525544203062),(elt 18420383328876796387),(elt 2113539562021462315)],[(elt 15548296717090164983),(elt 2501132979670531395),(elt 12462249413601862218),(elt 6649027407489505010),(elt 13806547168693016607)],[(elt 8674923682226779065),(elt 8867587237663779978),(elt 4426660936701666409),(elt 11270831681319588889),(elt 12952576904251514287)]),([(elt 10929818819501948803),(elt 9675658214592980958),(elt 3124801381100127344),(elt 9741588486090528686),(elt 11913837116653756007)],[(elt 14955943237802476785),(elt 10611241276588336495),(elt 13141251541347576179),(elt 8383060495346147400),(elt 17252802984988208382)],[(elt 8003591456343245359),(elt 11819681889755794265),(elt 3033324422812568055),(elt 4404224071888755760),(elt 4325139730022662365)])]
private theorem uCQP:uA1l=uA1c.map (triMix (jet0.map (fun r=>shift r 4))):=by decide +kernel
private def uA1d:List V:=[[(elt 1644793022376234868),(elt 14506281205367383567),(elt 4114835570790066291),(elt 17070580702688771221),(elt 7942688314812580712),(elt 17952792890913949703),(elt 635007702591611636)],[(elt 7168755968977961337),(elt 2199564184031108991),(elt 11066518703239945325),(elt 14983924605454299211),(elt 8232871950504768032),(elt 17706850705063855620),(elt 11286722906627364218)],[(elt 2237691378989948922),(elt 10627180747688367205),(elt 4116128090693793617),(elt 13765460766030851429),(elt 18296521607459057193),(elt 16276266664676707348),(elt 11509538598512536050)],[(elt 10173300116809622978),(elt 13041203894134386463),(elt 15260956845282231022),(elt 13302786866334224919),(elt 6112718952643640947),(elt 4361887265967594992),(elt 5647924786033947551)]]
private def uA1m:List Trip:=[([(elt 1644793022376234868),(elt 14506281205367383567),(elt 4114835570790066291),(elt 17070580702688771221),(elt 7942688314812580712)],[(elt 17952792890913949703),(elt 635007702591611636),(elt 6667798668123310560),(elt 18045076670056666322),(elt 8841053704874257415)],[(elt 12984317541210520268),(elt 16492192717219969199),(elt 41784799606823729),(elt 5643339134623911883),(elt 3855843212982077532)]),([(elt 7168755968977961337),(elt 2199564184031108991),(elt 11066518703239945325),(elt 14983924605454299211),(elt 8232871950504768032)],[(elt 17706850705063855620),(elt 11286722906627364218),(elt 14861526646037291471),(elt 8129412516889221593),(elt 13116899856129046691)],[(elt 77149337869478163),(elt 14479850068999981456),(elt 11571278250151246940),(elt 15083262398912999568),(elt 3114745372118265737)]),([(elt 2237691378989948922),(elt 10627180747688367205),(elt 4116128090693793617),(elt 13765460766030851429),(elt 18296521607459057193)],[(elt 16276266664676707348),(elt 11509538598512536050),(elt 13467363748445946616),(elt 8115854631201374732),(elt 820978888721989060)],[0,0,0,0,0]),([(elt 10173300116809622978),(elt 13041203894134386463),(elt 15260956845282231022),(elt 13302786866334224919),(elt 6112718952643640947)],[(elt 4361887265967594992),(elt 5647924786033947551),(elt 9058571978349287331),(elt 6443365598021601130),(elt 10699479170231762286)],[0,0,0,0,0])]
private theorem uCQQ:uA1m=uA1d.map (triMix (jet0.map (fun r=>shift r 4))):=by decide +kernel
private def uA1e:List V:=[[(elt 17739262438978356619),(elt 8135704329664921585),(elt 6935826694164356746),(elt 4651178544753491493),(elt 2301200914064721708),(elt 3638113894463204708),(elt 10448078249175089252)],[(elt 14453691139311980255),(elt 17330507888541874032),(elt 17972550796396569662),(elt 5835098031589880891),(elt 11232755086143930789),(elt 2956072413465528544),(elt 10277079566244065626)],[(elt 6836700761139296893),(elt 11694768401204440363),(elt 7089865217821183595),(elt 9942273969497791369),(elt 17403466493107154575),(elt 5618708609808813921),(elt 1581594651869385767)],[(elt 3891268688410301188),(elt 4947590451701603164),(elt 13955686441222586177),(elt 2862206883034484848),(elt 10884232497174669789),(elt 12949425735760371672),(elt 4124797786089278916)]]
private def uA1n:List Trip:=[([(elt 17739262438978356619),(elt 8135704329664921585),(elt 6935826694164356746),(elt 4651178544753491493),(elt 2301200914064721708)],[(elt 3638113894463204708),(elt 10448078249175089252),(elt 13942659127925616244),(elt 11286703673862364648),(elt 17850882237302444058)],[0,0,0,0,0]),([(elt 14453691139311980255),(elt 17330507888541874032),(elt 17972550796396569662),(elt 5835098031589880891),(elt 11232755086143930789)],[(elt 2956072413465528544),(elt 10277079566244065626),(elt 9558087568854184458),(elt 3201460820544545354),(elt 1755228203976242707)],[0,0,0,0,0]),([(elt 6836700761139296893),(elt 11694768401204440363),(elt 7089865217821183595),(elt 9942273969497791369),(elt 17403466493107154575)],[(elt 5618708609808813921),(elt 1581594651869385767),(elt 11947871435144237710),(elt 14358752788886064144),(elt 18270279502196323878)],[0,0,0,0,0]),([(elt 3891268688410301188),(elt 4947590451701603164),(elt 13955686441222586177),(elt 2862206883034484848),(elt 10884232497174669789)],[(elt 12949425735760371672),(elt 4124797786089278916),(elt 1405049276842139288),(elt 10037432697038302590),(elt 16316307194258722185)],[0,0,0,0,0])]
private theorem uCQR:uA1n=uA1e.map (triMix (jet0.map (fun r=>shift r 4))):=by decide +kernel
private def uA1f:List V:=[[(elt 15848536879690685529),(elt 7921228380838953327),(elt 938358635099424918),(elt 9308380996490304651),(elt 793356390623711160),(elt 12124465519006968638),(elt 2674675983611249618)],[(elt 2458983621123998751),(elt 14327907461005029247),(elt 5414856514462107913),(elt 7808655427438531707),(elt 9559439170665948033),(elt 18415090391820626918),(elt 17709012147605205984)],[(elt 2513831062397108149),(elt 15354200972041261557),(elt 17127205334521803356),(elt 5882690030485036813),(elt 1180226444077417338),(elt 11481269752404296719),(elt 7279760377231265536)],[(elt 7397436100518032755),(elt 12203588713587182723),(elt 7451403688483880443),(elt 10337392404074611095),(elt 1915026895112732180),(elt 15040792228341745751),(elt 6792686179875988613)]]
private def uA1o:List Trip:=[([(elt 15848536879690685529),(elt 7921228380838953327),(elt 938358635099424918),(elt 9308380996490304651),(elt 793356390623711160)],[(elt 12124465519006968638),(elt 2674675983611249618),(elt 13372014596871506507),(elt 5595922073078770623),(elt 293583822960291141)],[0,0,0,0,0]),([(elt 2458983621123998751),(elt 14327907461005029247),(elt 5414856514462107913),(elt 7808655427438531707),(elt 9559439170665948033)],[(elt 18415090391820626918),(elt 17709012147605205984),(elt 610022048410215700),(elt 6067754888361329988),(elt 14031357145924578347)],[0,0,0,0,0]),([(elt 2513831062397108149),(elt 15354200972041261557),(elt 17127205334521803356),(elt 5882690030485036813),(elt 1180226444077417338)],[(elt 11481269752404296719),(elt 7279760377231265536),(elt 915821029474935487),(elt 9279237634513852264),(elt 4299348303388486291)],[0,0,0,0,0]),([(elt 7397436100518032755),(elt 12203588713587182723),(elt 7451403688483880443),(elt 10337392404074611095),(elt 1915026895112732180)],[(elt 15040792228341745751),(elt 6792686179875988613),(elt 15513963341528411815),(elt 9765038609264533546),(elt 15426797303047923138)],[0,0,0,0,0])]
private theorem uCQS:uA1o=uA1f.map (triMix (jet0.map (fun r=>shift r 4))):=by decide +kernel
private def uA1p:List V:=uA1X++uA1Y++uA1Z++uA1a++uA1b++uA1c++uA1d++uA1e++uA1f
private def jet0x4:List Trip:=uA1g++uA1h++uA1i++uA1j++uA1k++uA1l++uA1m++uA1n++uA1o
private theorem uCQJ:jet0x4=uA1p.map (triMix (jet0.map (fun r=>shift r 4))):=by
 simp only [jet0x4,uA1p,List.map_append,uCQK,uCQL,uCQM,uCQN,uCQO,uCQP,uCQQ,uCQR,uCQS]
private def uA1q:List V:=[[],[],[],[]]
private def uA11:List Trip:=[([],[],[]),([],[],[]),([],[],[]),([],[],[])]
private theorem uCQU:uA11=uA1q.map (triMix (jet0.map (fun r=>shift r 5))):=by decide +kernel
private def uA1r:List V:=[[],[],[],[]]
private def uA12:List Trip:=[([],[],[]),([],[],[]),([],[],[]),([],[],[])]
private theorem uCQW:uA12=uA1r.map (triMix (jet0.map (fun r=>shift r 5))):=by decide +kernel
private def uA1t:List V:=[[],[],[],[]]
private def uA14:List Trip:=[([],[],[]),([],[],[]),([],[],[]),([],[],[])]
private theorem uCQX:uA14=uA1t.map (triMix (jet0.map (fun r=>shift r 5))):=by decide +kernel
private def uA1u:List V:=[[],[],[],[]]
private def uA15:List Trip:=[([],[],[]),([],[],[]),([],[],[]),([],[],[])]
private theorem uCQY:uA15=uA1u.map (triMix (jet0.map (fun r=>shift r 5))):=by decide +kernel
private def uA1v:List V:=[[],[],[],[]]
private def uA16:List Trip:=[([],[],[]),([],[],[]),([],[],[]),([],[],[])]
private theorem uCQZ:uA16=uA1v.map (triMix (jet0.map (fun r=>shift r 5))):=by decide +kernel
private def uA1w:List V:=[[],[],[],[]]
private def uA17:List Trip:=[([],[],[]),([],[],[]),([],[],[]),([],[],[])]
private theorem uCQa:uA17=uA1w.map (triMix (jet0.map (fun r=>shift r 5))):=by decide +kernel
private def uA1x:List V:=[[(elt 8308037061274400691),(elt 9032956999602601848),(elt 16986241851486835651),(elt 12537424479254601812),(elt 1173830127203659289),(elt 8330352630601544866),(elt 8520909824976898485)],[(elt 17324676852509436069),(elt 6025508199712688519),(elt 1089886766748580484),(elt 18209072130224450777),(elt 7870758490700123499),(elt 12355480440174272782),(elt 14743926617076607931)],[(elt 6550577421107836985),(elt 477233604832122271),(elt 2788460370565865292),(elt 3857664885553107771),(elt 13465569176012889105),(elt 11368778603182054982),(elt 18389046883295822884)],[(elt 5676038176032285908),(elt 2710279469901502196),(elt 143993801336294077),(elt 5195013136456078148),(elt 16918374769437497442),(elt 11753075588857619089),(elt 14964317669247982019)]]
private def uA18:List Trip:=[([(elt 8308037061274400691),(elt 9032956999602601848),(elt 16986241851486835651),(elt 12537424479254601812),(elt 1173830127203659289)],[(elt 8330352630601544866),(elt 8520909824976898485),(elt 4089706092292389127),(elt 13523234412364709289),(elt 11296126437913827610)],[0,0,0,0,0]),([(elt 17324676852509436069),(elt 6025508199712688519),(elt 1089886766748580484),(elt 18209072130224450777),(elt 7870758490700123499)],[(elt 12355480440174272782),(elt 14743926617076607931),(elt 11111305536927602438),(elt 3670232911805574578),(elt 9033535405151136470)],[0,0,0,0,0]),([(elt 6550577421107836985),(elt 477233604832122271),(elt 2788460370565865292),(elt 3857664885553107771),(elt 13465569176012889105)],[(elt 11368778603182054982),(elt 18389046883295822884),(elt 13673116244027277010),(elt 13565234926582760302),(elt 229062137609304711)],[0,0,0,0,0]),([(elt 5676038176032285908),(elt 2710279469901502196),(elt 143993801336294077),(elt 5195013136456078148),(elt 16918374769437497442)],[(elt 11753075588857619089),(elt 14964317669247982019),(elt 1770148862929281681),(elt 8085837955514576971),(elt 5657268170925489686)],[0,0,0,0,0])]
private theorem uCQb:uA18=uA1x.map (triMix (jet0.map (fun r=>shift r 5))):=by decide +kernel
private def uA1y:List V:=[[(elt 17761637627336924410),(elt 4388864887200029116),(elt 15944987695661182040),(elt 16079824675461138317),(elt 3515646094745423873),(elt 13381047962363686027),(elt 9590267645535462720)],[(elt 17627732931085446992),(elt 4426598795989261411),(elt 11774531668190311161),(elt 12939952429749776993),(elt 11836210258330742783),(elt 8812228705827901724),(elt 11820611808197983231)],[(elt 2706852118742037556),(elt 15197700927279385648),(elt 6313602002252053128),(elt 18421664949358297708),(elt 12938088029930269594),(elt 11945597099231895343),(elt 10765750240343869304)],[(elt 2228725868123602007),(elt 7464912540309335694),(elt 16142683329973252052),(elt 1532206666080253395),(elt 3228500121542615643),(elt 12815509483799072513),(elt 1464987692800462068)]]
private def uA19:List Trip:=[([(elt 17761637627336924410),(elt 4388864887200029116),(elt 15944987695661182040),(elt 16079824675461138317),(elt 3515646094745423873)],[(elt 13381047962363686027),(elt 9590267645535462720),(elt 11983723300708109294),(elt 7556602494203066245),(elt 4701295953173401326)],[0,0,0,0,0]),([(elt 17627732931085446992),(elt 4426598795989261411),(elt 11774531668190311161),(elt 12939952429749776993),(elt 11836210258330742783)],[(elt 8812228705827901724),(elt 11820611808197983231),(elt 10818278783258702838),(elt 342385236487863428),(elt 8856914387073361068)],[0,0,0,0,0]),([(elt 2706852118742037556),(elt 15197700927279385648),(elt 6313602002252053128),(elt 18421664949358297708),(elt 12938088029930269594)],[(elt 11945597099231895343),(elt 10765750240343869304),(elt 10699399573492335315),(elt 2352118099511088046),(elt 9052146067357964205)],[0,0,0,0,0]),([(elt 2228725868123602007),(elt 7464912540309335694),(elt 16142683329973252052),(elt 1532206666080253395),(elt 3228500121542615643)],[(elt 12815509483799072513),(elt 1464987692800462068),(elt 6349596061157660111),(elt 4605002802127602170),(elt 17963537312904738681)],[0,0,0,0,0])]
private theorem uCQc:uA19=uA1y.map (triMix (jet0.map (fun r=>shift r 5))):=by decide +kernel
private def uA1z:List V:=[[(elt 1440040182034945148),(elt 17875181535047397811),(elt 1053510732847173800),(elt 14970421690710010532),(elt 428523560562768787),(elt 4382777107350544919),(elt 9089546884152560167)],[(elt 2266876035756118205),(elt 8369989833291405215),(elt 11583497831038751151),(elt 6978131628128106687),(elt 14081597392788249779),(elt 10302182032642937975),(elt 9956086179811209079)],[(elt 16800395832086308233),(elt 7992641355002831757),(elt 8979307175306226087),(elt 14339382713042667415),(elt 690692689084029495),(elt 14855133900773231537),(elt 6510561292222624216)],[(elt 1828783614279362793),(elt 10093166861321854014),(elt 11924538151192212422),(elt 16429642454997762335),(elt 8713957044952937356),(elt 1541735234511578791),(elt 7804303406614881767)]]
private def uA2A:List Trip:=[([(elt 1440040182034945148),(elt 17875181535047397811),(elt 1053510732847173800),(elt 14970421690710010532),(elt 428523560562768787)],[(elt 4382777107350544919),(elt 9089546884152560167),(elt 10957184978016651033),(elt 11659170367329450502),(elt 5175679804946326141)],[0,0,0,0,0]),([(elt 2266876035756118205),(elt 8369989833291405215),(elt 11583497831038751151),(elt 6978131628128106687),(elt 14081597392788249779)],[(elt 10302182032642937975),(elt 9956086179811209079),(elt 1740431408210637048),(elt 12416558046324871436),(elt 17900006228646420668)],[0,0,0,0,0]),([(elt 16800395832086308233),(elt 7992641355002831757),(elt 8979307175306226087),(elt 14339382713042667415),(elt 690692689084029495)],[(elt 14855133900773231537),(elt 6510561292222624216),(elt 7677823213183929614),(elt 18277957803975630174),(elt 17722534553999906488)],[0,0,0,0,0]),([(elt 1828783614279362793),(elt 10093166861321854014),(elt 11924538151192212422),(elt 16429642454997762335),(elt 8713957044952937356)],[(elt 1541735234511578791),(elt 7804303406614881767),(elt 16630893732969310327),(elt 493143505007843501),(elt 15363433905287735694)],[0,0,0,0,0])]
private theorem uCQd:uA2A=uA1z.map (triMix (jet0.map (fun r=>shift r 5))):=by decide +kernel
private def uA10:List V:=[[(elt 53001809230115661),(elt 14938811961053897392),(elt 5685763305254452655),(elt 6554789445247959412),(elt 2008428213241191787),(elt 11669635472641953771),(elt 6577631452161310424)],[(elt 11632603563191502945),(elt 14964099943291955805),(elt 2133342785829751743),(elt 12597320458931460395),(elt 14231973732700496765),(elt 8550981875573509782),(elt 2858337464081818786)],[(elt 14178688784148464391),(elt 5014362777824799465),(elt 5011415569593850042),(elt 332274735539205937),(elt 8018366332733394401),(elt 8674923682226779065),(elt 8867587237663779978)],[(elt 15001771652174356310),(elt 7747883144695441890),(elt 9207552868839094995),(elt 5385089637620974358),(elt 16722342752344433768),(elt 8003591456343245359),(elt 11819681889755794265)]]
private def uA2B:List Trip:=[([(elt 53001809230115661),(elt 14938811961053897392),(elt 5685763305254452655),(elt 6554789445247959412),(elt 2008428213241191787)],[(elt 11669635472641953771),(elt 6577631452161310424),(elt 1871186604162767164),(elt 9849885730128747969),(elt 16292488774546170005)],[0,0,0,0,0]),([(elt 11632603563191502945),(elt 14964099943291955805),(elt 2133342785829751743),(elt 12597320458931460395),(elt 14231973732700496765)],[(elt 8550981875573509782),(elt 2858337464081818786),(elt 1354320643661376976),(elt 9896485743924246057),(elt 12904055389388782172)],[0,0,0,0,0]),([(elt 14178688784148464391),(elt 5014362777824799465),(elt 5011415569593850042),(elt 332274735539205937),(elt 8018366332733394401)],[(elt 8674923682226779065),(elt 8867587237663779978),(elt 4426660936701666409),(elt 11270831681319588889),(elt 12952576904251514287)],[0,0,0,0,0]),([(elt 15001771652174356310),(elt 7747883144695441890),(elt 9207552868839094995),(elt 5385089637620974358),(elt 16722342752344433768)],[(elt 8003591456343245359),(elt 11819681889755794265),(elt 3033324422812568055),(elt 4404224071888755760),(elt 4325139730022662365)],[0,0,0,0,0])]
private theorem uCQe:uA2B=uA10.map (triMix (jet0.map (fun r=>shift r 5))):=by decide +kernel
private def uA1s:List V:=[[(elt 11914950311276253656),(elt 10269926062854267557),(elt 3686746296942604294),(elt 16482566744527122768),(elt 2725005287225137859),(elt 12984317541210520268),(elt 16492192717219969199)],[(elt 6624821338155170026),(elt 9638237094123993326),(elt 16824791147572369075),(elt 7522688078309742848),(elt 14168382198302413850),(elt 77149337869478163),(elt 14479850068999981456)]]
private def uA13:List Trip:=[([(elt 11914950311276253656),(elt 10269926062854267557),(elt 3686746296942604294),(elt 16482566744527122768),(elt 2725005287225137859)],[(elt 12984317541210520268),(elt 16492192717219969199),(elt 41784799606823729),(elt 5643339134623911883),(elt 3855843212982077532)],[0,0,0,0,0]),([(elt 6624821338155170026),(elt 9638237094123993326),(elt 16824791147572369075),(elt 7522688078309742848),(elt 14168382198302413850)],[(elt 77149337869478163),(elt 14479850068999981456),(elt 11571278250151246940),(elt 15083262398912999568),(elt 3114745372118265737)],[0,0,0,0,0])]
private theorem uCQV:uA13=uA1s.map (triMix (jet0.map (fun r=>shift r 5))):=by decide +kernel
private def uA2C:List V:=uA1q++uA1r++uA1t++uA1u++uA1v++uA1w++uA1x++uA1y++uA1z++uA10++uA1s
private def jet0x5:List Trip:=uA11++uA12++uA14++uA15++uA16++uA17++uA18++uA19++uA2A++uA2B++uA13
private theorem uCQT:jet0x5=uA2C.map (triMix (jet0.map (fun r=>shift r 5))):=by
 simp only [jet0x5,uA2C,List.map_append,uCQU,uCQW,uCQX,uCQY,uCQZ,uCQa,uCQb,uCQc,uCQd,uCQe,uCQV]
private theorem close0 (v:List F) (q:F) (h:∀r∈jet0,see η v q r=0):
 val η (vp v 0) [1,0,0,0,0]=0:=by
 have h0:=transport η v q _ h 0 _ _ uCPi
 have h1:=transport η v q _ h 1 _ _ uCPr
 have h2:=transport η v q _ h 2 _ _ uCP0
 have h3:=transport η v q _ h 3 _ _ uCP9
 have h4:=transport η v q _ h 4 _ _ uCQJ
 have h5:=transport η v q _ h 5 _ _ uCQT
 have r0:evs η (vp v 0) q (col jet0x0 0)=val η (vp v 0) [1,0,0,0,0]:=by
  rw[show (col jet0x0 0)=[1,0,0,0,0]::List.replicate 30 nil5 by decide +kernel,evs,evs_zero η _ _ _ (by simp),mul_zero,add_zero]
 have r1:evs η (vp v 1) q (pplus (col jet0x0 1) (col jet0x1 0))=0:=by
  apply evs_zero
  decide +kernel
 have r2:evs η (vp v 2) q (pplus (pplus (List.replicate (2^0) []++(col jet0x0 2)) (col jet0x1 1)) (col jet0x2 0))=0:=by
  apply evs_zero
  decide +kernel
 have r3:evs η (vp v 3) q (pplus (pplus (List.replicate (2^1) []++(col jet0x1 2)) (col jet0x2 1)) (col jet0x3 0))=0:=by
  apply evs_zero
  decide +kernel
 have r4:evs η (vp v 4) q (pplus (pplus (List.replicate (2^2) []++(col jet0x2 2)) (col jet0x3 1)) (col jet0x4 0))=0:=by
  apply evs_zero
  decide +kernel
 have r5:evs η (vp v 5) q (pplus (pplus (List.replicate (2^3) []++(col jet0x3 2)) (col jet0x4 1)) (col jet0x5 0))=0:=by
  apply evs_zero
  decide +kernel
 have r6:evs η (vp v 6) q (pplus (List.replicate (2^4) []++(col jet0x4 2)) (col jet0x5 1))=0:=by
  apply evs_zero
  decide +kernel
 have r7:evs η (vp v 7) q (List.replicate (2^5) []++(col jet0x5 2))=0:=by
  apply evs_zero
  decide +kernel
 simp only [evs_plus,evs_pad] at r0 r1 r2 r3 r4 r5 r6 r7 h0 h1 h2 h3 h4 h5
 linear_combination h0 + h1 + h2 + h3 + h4 + h5 - r0 - r1 - r2 - r3 - r4 - r5 - r6 - r7
private def jet1:List Trip:=[(a0,nil5,c0),(a1,nil5,c1),(a2,nil5,c2),(a3,nil5,c3),(a4,nil5,c4),(a5,nil5,c5),(a6,nil5,c6)]
private def uA2G:List V:=[[1,0,0,0,0,(elt 721717422554564494),(elt 11241736784413788205)]]
private def uA2H:List Trip:=[([1,0,0,0,0],[0,0,0,0,0],[(elt 18258384131613254899),(elt 16191416940701239218),(elt 3876938464753964151),(elt 3958418525424013406),(elt 17465798177628866488)])]
private theorem uCQi:uA2H=uA2G.map (triMix (jet1.map (fun r=>shift r 0))):=by decide +kernel
private def uA2I:List V:=uA2G
private def jet1x0:List Trip:=uA2H
private theorem uCQh:jet1x0=uA2I.map (triMix (jet1.map (fun r=>shift r 0))):=by
 simp only [jet1x0,uA2I,List.map_append,uCQi]
private def uCQk:List V:=[]
private def jet1x1:List Trip:=[]
private theorem uCQj:jet1x1=uCQk.map (triMix (jet1.map (fun r=>shift r 1))):=by
 rfl
private def uA2J:List V:=[[(elt 18258384131613254899),(elt 16191416940701239218),(elt 3876938464753964151),(elt 3958418525424013406),(elt 17465798177628866488),(elt 449687479116474007),(elt 11913411008030549254)]]
private def uA2K:List Trip:=[([(elt 18258384131613254899),(elt 16191416940701239218),(elt 3876938464753964151),(elt 3958418525424013406),(elt 17465798177628866488)],[0,0,0,0,0],[(elt 11157180038474007876),(elt 3172567729851473843),(elt 982651525379501828),(elt 11401663395808400649),(elt 668687609794781444)])]
private theorem uCQm:uA2K=uA2J.map (triMix (jet1.map (fun r=>shift r 2))):=by decide +kernel
private def uA2L:List V:=uA2J
private def jet1x2:List Trip:=uA2K
private theorem uCQl:jet1x2=uA2L.map (triMix (jet1.map (fun r=>shift r 2))):=by
 simp only [jet1x2,uA2L,List.map_append,uCQm]
private def uCQo:List V:=[]
private def jet1x3:List Trip:=[]
private theorem uCQn:jet1x3=uCQo.map (triMix (jet1.map (fun r=>shift r 3))):=by
 rfl
private def uA2M:List V:=[[(elt 11157180038474007876),(elt 3172567729851473843),(elt 982651525379501828),(elt 11401663395808400649),(elt 668687609794781444),(elt 6162517772401116712),0]]
private def uA2N:List Trip:=[([(elt 11157180038474007876),(elt 3172567729851473843),(elt 982651525379501828),(elt 11401663395808400649),(elt 668687609794781444)],[0,0,0,0,0],[0,0,0,0,0])]
private theorem uCQq:uA2N=uA2M.map (triMix (jet1.map (fun r=>shift r 4))):=by decide +kernel
private def uA2O:List V:=uA2M
private def jet1x4:List Trip:=uA2N
private theorem uCQp:jet1x4=uA2O.map (triMix (jet1.map (fun r=>shift r 4))):=by
 simp only [jet1x4,uA2O,List.map_append,uCQq]
private theorem close1 (v:List F) (h:∀r∈jet1,see η v 1 r=0):
 val η (vp v 0) [1,0,0,0,0]=0:=by
 have h0:=transport η v 1 _ h 0 _ _ uCQh
 have h1:=transport η v 1 _ h 1 _ _ uCQj
 have h2:=transport η v 1 _ h 2 _ _ uCQl
 have h3:=transport η v 1 _ h 3 _ _ uCQn
 have h4:=transport η v 1 _ h 4 _ _ uCQp
 have r0:evs η (vp v 0) 1 (col jet1x0 0)=val η (vp v 0) [1,0,0,0,0]:=by
  rw[show (col jet1x0 0)=[1,0,0,0,0]::List.replicate 0 nil5 by decide +kernel,evs,evs_zero η _ _ _ (by simp),mul_zero,add_zero]
 have r1:evs η (vp v 1) 1 (pplus (col jet1x0 1) (col jet1x1 0))=0:=by
  apply evs_zero
  decide +kernel
 have r2:evs η (vp v 2) 1 (pplus (pplus (col jet1x0 2) (col jet1x1 1)) (col jet1x2 0))=0:=by
  apply evs_zero
  decide +kernel
 have r3:evs η (vp v 3) 1 (pplus (pplus (col jet1x1 2) (col jet1x2 1)) (col jet1x3 0))=0:=by
  apply evs_zero
  decide +kernel
 have r4:evs η (vp v 4) 1 (pplus (pplus (col jet1x2 2) (col jet1x3 1)) (col jet1x4 0))=0:=by
  apply evs_zero
  decide +kernel
 have r5:evs η (vp v 5) 1 (pplus (col jet1x3 2) (col jet1x4 1))=0:=by
  apply evs_zero
  decide +kernel
 have r6:evs η (vp v 6) 1 (col jet1x4 2)=0:=by
  apply evs_zero
  decide +kernel
 simp only [evs_plus,evs_pad,one_pow] at r0 r1 r2 r3 r4 r5 r6 h0 h1 h2 h3 h4
 linear_combination h0 + h1 + h2 + h3 + h4 - r0 - r1 - r2 - r3 - r4 - r5 - r6
private def jet2:List Trip:=[(nil5,b0,c0),(nil5,b1,c1),(nil5,b2,c2),(nil5,b3,c3),(nil5,b4,c4),(nil5,b5,c5),(nil5,b6,c6)]
private def uA2P:List V:=[[(elt 9605216734671108963),(elt 5829213308838280519),(elt 4687663088020782387),(elt 9253559431910720695),(elt 11895844211308022400),1,0]]
private def uA2Q:List Trip:=[([0,0,0,0,0],[1,0,0,0,0],[(elt 8819763365643967202),(elt 10191705564796350057),(elt 3465920026121995376),(elt 11947712534591454491),(elt 6210339070102333501)])]
private theorem uCQs:uA2Q=uA2P.map (triMix (jet2.map (fun r=>shift r 0))):=by decide +kernel
private def uA2R:List V:=uA2P
private def jet2x0:List Trip:=uA2Q
private theorem uCQr:jet2x0=uA2R.map (triMix (jet2.map (fun r=>shift r 0))):=by
 simp only [jet2x0,uA2R,List.map_append,uCQs]
private def uA2S:List V:=[[(elt 9032087678257484940),(elt 2134213156282405473),(elt 10121535144361424241),(elt 1411720013906877053),(elt 10259386360004103318),(elt 8819763365643967202),(elt 10191705564796350057)]]
private def uA2T:List Trip:=[([0,0,0,0,0],[(elt 8819763365643967202),(elt 10191705564796350057),(elt 3465920026121995376),(elt 11947712534591454491),(elt 6210339070102333501)],[(elt 17369004466370023678),0,(elt 17142716798407226013),(elt 6204117020678100461),(elt 6612212069218686890)])]
private theorem uCQu:uA2T=uA2S.map (triMix (jet2.map (fun r=>shift r 1))):=by decide +kernel
private def uA2U:List V:=uA2S
private def jet2x1:List Trip:=uA2T
private theorem uCQt:jet2x1=uA2U.map (triMix (jet2.map (fun r=>shift r 1))):=by
 simp only [jet2x1,uA2U,List.map_append,uCQu]
private def uA2V:List V:=[[(elt 11693062727425990437),(elt 413784174564768618),(elt 16048153865857673036),(elt 17668118067791152333),(elt 4913540413769801310),(elt 17369004466370023678),0]]
private def uA2W:List Trip:=[([0,0,0,0,0],[(elt 17369004466370023678),0,(elt 17142716798407226013),(elt 6204117020678100461),(elt 6612212069218686890)],[0,0,0,0,0])]
private theorem uCQw:uA2W=uA2V.map (triMix (jet2.map (fun r=>shift r 2))):=by decide +kernel
private def uA2X:List V:=uA2V
private def jet2x2:List Trip:=uA2W
private theorem uCQv:jet2x2=uA2X.map (triMix (jet2.map (fun r=>shift r 2))):=by
 simp only [jet2x2,uA2X,List.map_append,uCQw]
private theorem close2 (v:List F) (h:∀r∈jet2,see η v 1 r=0):
 val η (vp v 1) [1,0,0,0,0]=0:=by
 have h0:=transport η v 1 _ h 0 _ _ uCQr
 have h1:=transport η v 1 _ h 1 _ _ uCQt
 have h2:=transport η v 1 _ h 2 _ _ uCQv
 have r0:evs η (vp v 0) 1 (col jet2x0 0)=0:=by
  apply evs_zero
  decide +kernel
 have r1:evs η (vp v 1) 1 (pplus (col jet2x0 1) (col jet2x1 0))=val η (vp v 1) [1,0,0,0,0]:=by
  rw[show (pplus (col jet2x0 1) (col jet2x1 0))=[1,0,0,0,0]::List.replicate 0 nil5 by decide +kernel,evs,evs_zero η _ _ _ (by simp),mul_zero,add_zero]
 have r2:evs η (vp v 2) 1 (pplus (pplus (col jet2x0 2) (col jet2x1 1)) (col jet2x2 0))=0:=by
  apply evs_zero
  decide +kernel
 have r3:evs η (vp v 3) 1 (pplus (col jet2x1 2) (col jet2x2 1))=0:=by
  apply evs_zero
  decide +kernel
 have r4:evs η (vp v 4) 1 (col jet2x2 2)=0:=by
  apply evs_zero
  decide +kernel
 simp only [evs_plus,evs_pad,one_pow] at r0 r1 r2 r3 r4 h0 h1 h2
 linear_combination h0 + h1 + h2 - r0 - r1 - r2 - r3 - r4
private def jet3:List Trip:=[(nil5,nil5,c0),(nil5,nil5,c1),(nil5,nil5,c2),(nil5,nil5,c3),(nil5,nil5,c4),(nil5,nil5,c5),(nil5,nil5,c6)]
private def uA2Y:List V:=[[(elt 12272320394818760913),(elt 8629908978041007212),(elt 8026416089107069885),(elt 4686171688000989930),(elt 3389905386577656542),0,0]]
private def uA2Z:List Trip:=[([0,0,0,0,0],[0,0,0,0,0],[1,0,0,0,0])]
private theorem uCQy:uA2Z=uA2Y.map (triMix (jet3.map (fun r=>shift r 0))):=by decide +kernel
private def uA2a:List V:=uA2Y
private def jet3x0:List Trip:=uA2Z
private theorem uCQx:jet3x0=uA2a.map (triMix (jet3.map (fun r=>shift r 0))):=by
 simp only [jet3x0,uA2a,List.map_append,uCQy]
private theorem close3 (v:List F) (h:∀r∈jet3,see η v 1 r=0):
 val η (vp v 2) [1,0,0,0,0]=0:=by
 have h0:=transport η v 1 _ h 0 _ _ uCQx
 have r0:evs η (vp v 0) 1 (col jet3x0 0)=0:=by
  apply evs_zero
  decide +kernel
 have r1:evs η (vp v 1) 1 (col jet3x0 1)=0:=by
  apply evs_zero
  decide +kernel
 have r2:evs η (vp v 2) 1 (col jet3x0 2)=val η (vp v 2) [1,0,0,0,0]:=by
  rw[show (col jet3x0 2)=[1,0,0,0,0]::List.replicate 0 nil5 by decide +kernel,evs,evs_zero η _ _ _ (by simp),mul_zero,add_zero]
 simp only [evs_plus,evs_pad,one_pow] at r0 r1 r2 h0
 linear_combination h0 - r0 - r1 - r2

private theorem vp_scale (w:List F) (r:F) (j:ℕ):
 vp (w.map (r*·)) j=(vp w j).map ((r^(2^j))*·):=by
 simp [vp,List.map_map,Function.comp_def,mul_pow]
private theorem uAX0 (v:List F):val η v nil5=0:=by
 have z:=evs_zero η v 1 [nil5] (by simp)
 simpa [evs] using z
private theorem scale0 (x y z q r k:F) (w:List F) (a b c:V)
 (ha:k*x=r) (hb:k*y=r^2) (hc:k*z=q*r^4)
 (g:Good η x y z w a b c):see η (w.map (r*·)) q (a,b,c)=0:=by
 unfold Good at g
 have h:=congrArg (k*·) g
 simp only[mul_add,←mul_assoc,ha,hb,hc,mul_zero,zero_mul,zero_add,add_zero] at h
 simp only [see,vp_scale,scale_vars,uAX0,mul_zero,zero_add,add_zero]
 norm_num only[Nat.reducePow]
 linear_combination h
private theorem scale1 (x y z q r k:F) (w:List F) (a b c:V)
 (ha:k*x=r) (hb:k*y=0) (hc:k*z=q*r^4)
 (g:Good η x y z w a b c):see η (w.map (r*·)) q (a,nil5,c)=0:=by
 unfold Good at g
 have h:=congrArg (k*·) g
 simp only[mul_add,←mul_assoc,ha,hb,hc,mul_zero,zero_mul,zero_add,add_zero] at h
 simp only [see,vp_scale,scale_vars,uAX0,mul_zero,zero_add,add_zero]
 norm_num only[Nat.reducePow]
 linear_combination h
private theorem scale2 (x y z q r k:F) (w:List F) (a b c:V)
 (ha:k*x=0) (hb:k*y=r^2) (hc:k*z=q*r^4)
 (g:Good η x y z w a b c):see η (w.map (r*·)) q (nil5,b,c)=0:=by
 unfold Good at g
 have h:=congrArg (k*·) g
 simp only[mul_add,←mul_assoc,ha,hb,hc,mul_zero,zero_mul,zero_add,add_zero] at h
 simp only [see,vp_scale,scale_vars,uAX0,mul_zero,zero_add,add_zero]
 norm_num only[Nat.reducePow]
 linear_combination h
private theorem scale3 (x y z q r k:F) (w:List F) (a b c:V)
 (ha:k*x=0) (hb:k*y=0) (hc:k*z=q*r^4)
 (g:Good η x y z w a b c):see η (w.map (r*·)) q (nil5,nil5,c)=0:=by
 unfold Good at g
 have h:=congrArg (k*·) g
 simp only[mul_add,←mul_assoc,ha,hb,hc,mul_zero,zero_mul,zero_add,add_zero] at h
 simp only [see,vp_scale,scale_vars,uAX0,mul_zero,zero_add,add_zero]
 norm_num only[Nat.reducePow]
 linear_combination h
private theorem kill [IsAlgClosed F] (w:List F) (x y z:F) (zn:z≠0)
 (head:∀ (r:F), r≠0 → ∀ j:ℕ,val η (vp (w.map (r*·)) j) [1,0,0,0,0]≠0)
 (g0:Good η x y z w a0 b0 c0)
 (g1:Good η x y z w a1 b1 c1)
 (g2:Good η x y z w a2 b2 c2)
 (g3:Good η x y z w a3 b3 c3)
 (g4:Good η x y z w a4 b4 c4)
 (g5:Good η x y z w a5 b5 c5)
 (g6:Good η x y z w a6 b6 c6):False:=by
 by_cases xn:x=0
 ·by_cases yn:y=0
  ·let r:F:=1
   have rn:r≠0:=one_ne_zero
   let k:F:=1/z
   let q:F:=1
   have ha:k*x=0:=by rw[xn,mul_zero]
   have hb:k*y=0:=by rw[yn,mul_zero]
   have hc:k*z=q*r^4:=by simp [k,r,q,zn]
   apply head r rn 2
   apply close3 η _
   simp only[jet3,List.mem_cons,List.not_mem_nil,or_false]
   rintro a (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
   ·exact scale3 η x y z q r k w a0 b0 c0 ha hb hc g0
   ·exact scale3 η x y z q r k w a1 b1 c1 ha hb hc g1
   ·exact scale3 η x y z q r k w a2 b2 c2 ha hb hc g2
   ·exact scale3 η x y z q r k w a3 b3 c3 ha hb hc g3
   ·exact scale3 η x y z q r k w a4 b4 c4 ha hb hc g4
   ·exact scale3 η x y z q r k w a5 b5 c5 ha hb hc g5
   ·exact scale3 η x y z q r k w a6 b6 c6 ha hb hc g6
  obtain ⟨r,hr⟩:=IsAlgClosed.exists_pow_nat_eq (z/y) (show 0<2 by decide)
  have rn:r≠0:=by intro h;rw[h,zero_pow (by decide:2≠(0:ℕ))] at hr;exact div_ne_zero zn yn hr.symm
  let k:F:=r^2/y
  let q:F:=1
  have ha:k*x=0:=by rw[xn,mul_zero]
  have hb:k*y=r^2:=by exact div_mul_cancel₀ _ yn
  have hc:k*z=q*r^4:=by unfold k q;rw[show r^4=(r^2)^2 by ring,hr];ring
  apply head r rn 1
  apply close2 η _
  simp only[jet2,List.mem_cons,List.not_mem_nil,or_false]
  rintro a (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  ·exact scale2 η x y z q r k w a0 b0 c0 ha hb hc g0
  ·exact scale2 η x y z q r k w a1 b1 c1 ha hb hc g1
  ·exact scale2 η x y z q r k w a2 b2 c2 ha hb hc g2
  ·exact scale2 η x y z q r k w a3 b3 c3 ha hb hc g3
  ·exact scale2 η x y z q r k w a4 b4 c4 ha hb hc g4
  ·exact scale2 η x y z q r k w a5 b5 c5 ha hb hc g5
  ·exact scale2 η x y z q r k w a6 b6 c6 ha hb hc g6
 by_cases yn:y=0
 ·obtain ⟨r,hr⟩:=IsAlgClosed.exists_pow_nat_eq (z/x) (show 0<3 by decide)
  have rn:r≠0:=by intro h;rw[h,zero_pow (by decide:3≠(0:ℕ))] at hr;exact div_ne_zero zn xn hr.symm
  let k:F:=r/x
  let q:F:=1
  have ha:k*x=r:=by exact div_mul_cancel₀ _ xn
  have hb:k*y=0:=by rw[yn,mul_zero]
  have hc:k*z=q*r^4:=by unfold k q;rw[show r^4=r*r^3 by ring,hr];ring
  apply head r rn 0
  apply close1 η _
  simp only[jet1,List.mem_cons,List.not_mem_nil,or_false]
  rintro a (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  ·exact scale1 η x y z q r k w a0 b0 c0 ha hb hc g0
  ·exact scale1 η x y z q r k w a1 b1 c1 ha hb hc g1
  ·exact scale1 η x y z q r k w a2 b2 c2 ha hb hc g2
  ·exact scale1 η x y z q r k w a3 b3 c3 ha hb hc g3
  ·exact scale1 η x y z q r k w a4 b4 c4 ha hb hc g4
  ·exact scale1 η x y z q r k w a5 b5 c5 ha hb hc g5
  ·exact scale1 η x y z q r k w a6 b6 c6 ha hb hc g6
 let r:=y/x
 have rn:r≠0:=div_ne_zero yn xn
 let k:F:=r/x
 let q:F:=(k*z)/r^4
 have ha:k*x=r:=by exact div_mul_cancel₀ _ xn
 have hb:k*y=r^2:=by unfold k r;ring
 have hc:k*z=q*r^4:=by exact (div_mul_cancel₀ _ (pow_ne_zero 4 rn)).symm
 apply head r rn 0
 apply close0 η _ q
 simp only[jet0,List.mem_cons,List.not_mem_nil,or_false]
 rintro a (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
 ·exact scale0 η x y z q r k w a0 b0 c0 ha hb hc g0
 ·exact scale0 η x y z q r k w a1 b1 c1 ha hb hc g1
 ·exact scale0 η x y z q r k w a2 b2 c2 ha hb hc g2
 ·exact scale0 η x y z q r k w a3 b3 c3 ha hb hc g3
 ·exact scale0 η x y z q r k w a4 b4 c4 ha hb hc g4
 ·exact scale0 η x y z q r k w a5 b5 c5 ha hb hc g5
 ·exact scale0 η x y z q r k w a6 b6 c6 ha hb hc g6

/-- The binary domain has no such quartic compressed additive right factor. -/
theorem uCbT [IsAlgClosed F] (U:F[X]) (x y z:F)
 (eq:linear η row21=U+C x*U^64+C y*U^128+C z*U^256)
 (bound:U.natDegree<16384):False:=by
 have zn:z≠0:=by
  intro zz
  rw[zz,map_zero,zero_mul,add_zero] at eq
  exact A67.uA91 η U x y eq (by omega)
 obtain ⟨g0,g1,g2,g3,g4,g5,g6⟩:=conseq η U x y z eq bound
 apply kill η _ x y z zn _ g0 g1 g2 g3 g4 g5 g6
 intro r hr j
 simp [seed,vp,val,hr,pow_ne_zero _ hr]
end
end ProximityPrize.SubmissionBinaryLower.ucG.A74
