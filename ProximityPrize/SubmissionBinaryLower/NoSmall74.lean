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
variable {F:Type} [Field F] [CharP F 2](η:BF64 →+* F)
private def nt (j:ℕ):BF64:=atIndex row21 j
private lemma low (U:F[X])(i j:ℕ)(h:i<j):
 (U^(2^j)).coeff (2^i)=0:=by
 by_contra nz
 obtain ⟨k,e,_⟩:=uiL U j _ nz;have a:k≠0:=by intro z;rw[z,zero_mul] at e;exact (pow_ne_zero i (by decide:(2:ℕ)≠0)) e
 have b:2^i<2^j:=Nat.pow_lt_pow_right (by decide) h
 exact (not_le.mpr b) (e.symm ▸ (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero a)))
private lemma uAao (U:F[X])(i j:ℕ)(h:j<= i):
 (U^(2^j)).coeff (2^i)=(U.coeff (2^(i-j)))^(2^j):=by
 have a:2^i=2^(i-j)*2^j:=by rw[<-pow_add,Nat.sub_add_cancel h]
 rw[a,power]
private def atU (U:F[X])(j:ℕ):F:=U.coeff (2^j)
private lemma recurrence (U:F[X])(x y z:F)(e:linear η row21=U+C x*U^64+C y*U^128+C z*U^256)(j:ℕ):
 atU U j=η (nt j)+x*(if 6<=j then atU U (j-6) else 0)^64+
 y*(if 7<=j then atU U (j-7) else 0)^128+z*(if 8<=j then atU U (j-8) else 0)^256:=by
 have d:=congrArg (fun p:F[X]=>p.coeff (2^j)) e
 simp only[coeff_add,coeff_C_mul,uek] at d
 have sh (i:ℕ):(U^(2^i)).coeff (2^j)=(if i<=j then atU U (j-i) else 0)^(2^i):=by
  split
  .exact uAao U j i (by assumption)
  rw[low U j i (by omega),zero_pow (by positivity)]
 have a:=sh 6;have b:=sh 7;have c:=sh 8;norm_num only [Nat.reducePow] at a b c;rw[a,b,c] at d;unfold atU nt at *;rw[d]
 ring_nf
 simp [CharTwo.two_eq_zero]
private def times (u:V)(n:ℕ):V:=u.map (fun x=>fpow x n)
private def vp (u:List F)(n:ℕ):List F:=u.map (·^(2^n))
private def seed (x y z:F):List F:=[1,x,y,z,x*x^64]
private def coords (x y z:F):List F:=
 let w:=seed x y z
 w++(vp w 6).map (x*·)++(vp w 7).map (y*·)++(vp w 8).map (z*·)
private def mix:V -> List V -> V
 | a::as,p::ps=>A73.plus (sc a p) (mix as ps)
 | _,_=>[]
private lemma mix_ok (us:List F)(b:List V)(d:∀p∈b,val η us p=0)(a:V):
 val η us (mix a b)=0:=by
 induction b generalizing a with
 | nil=>cases a <;> cases us <;> rfl
 | cons p b ih=>
  cases a with
  | nil=>cases us <;> rfl
  | cons c cs=>
   rw[mix,vplus,vsc,d p (by simp),ih (fun q h=>d q (by simp [h])),mul_zero,add_zero]
private lemma vcat (us b:List F)(p q:V)(h:p.length=us.length):
 val η (us++b) (p++q)=val η us p + val η b q:=by
 induction us generalizing p with
 | nil=>cases p <;> simp_all [val]
 | cons u us ih=>
  cases p with
  | nil=>simp at h
  | cons a p=>
   simp only[List.length_cons,Nat.succ.injEq] at h;simp only[List.cons_append,val,ih p h,add_assoc]
private lemma four (x y z:F)(a b c d:V)(e:a.length=5)(f:b.length=5)(g:c.length=5):
 val η (coords x y z) (a++b++c++d)=
 val η (seed x y z) a + x*val η (vp (seed x y z) 6) b+
 y*val η (vp (seed x y z) 7) c+z*val η (vp (seed x y z) 8) d:=by
 unfold coords;dsimp only
 rw[vcat η _ _ _ _ (by simp[e,f,g,seed,vp]),vcat η _ _ _ _ (by simp[e,f,seed,vp]),
   vcat η _ _ _ _ (by simp[e,seed]),scale_vars,scale_vars,scale_vars]
private def block (j:ℕ)(a b c:V):V:=[nt j,0,0,0,0]++times a 6++times b 7++times c 8
private lemma block_eval (x y z:F)(j:ℕ)(a b c:V)(d:a.length=5)(e:b.length=5):
 val η (coords x y z) (block j a b c)=
 η (nt j)+x*(val η (seed x y z) a)^64+y*(val η (seed x y z) b)^128+
 z*(val η (seed x y z) c)^256:=by
 rw [block,four η x y z _ _ _ _ rfl (by simp[times,d]) (by simp[times,e])]
 unfold times vp;rw[vpow,vpow,vpow];simp only[seed,val,map_zero,zero_mul,mul_one,zero_add,add_zero]
 rfl
private def nil5:V:=[0,0,0,0,0]
private def pad (a:V):V:=a++nil5++nil5++nil5
private lemma pad_eq (x y z:F)(a:V)(b:a.length=5):
 val η (coords x y z) (pad a)=val η (seed x y z) a:=by
 rw [pad,four η x y z _ _ _ _ b rfl rfl];simp [nil5,seed,vp,val]
private lemma sumzero (u v:F)(h:u+v=0):u=v:=by
 calc
  u=(u+v)+v:=by rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
  _=v:=by rw[h,zero_add]
private def initial (j:ℕ):V:=[nt j,if 6<=j then fpow (nt (j-6)) 6 else 0,
 if 7<=j then fpow (nt (j-7)) 7 else 0,if 8<=j then fpow (nt (j-8)) 8 else 0,0]
private lemma early (U:F[X])(x y z:F)(a:linear η row21=U+C x*U^64+C y*U^128+C z*U^256)(j:ℕ)(b:j<12):
 atU U j=val η (seed x y z) (initial j):=by
 have base (i:ℕ) (hi:i<6):atU U i=η (nt i):=by
  rw[recurrence η U x y z a i,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  simp
 rw[recurrence η U x y z a j];simp only[seed,initial,val,base (j-6) (by omega),base (j-7) (by omega),base (j-8) (by omega)]
 split_ifs <;> simp only[sqBF,map_zero,map_pow,add_zero,zero_mul,mul_zero,mul_one] <;> ring
private def u0:V:=[(elt 0xd1a5130963a5418d),0,0,0,0]
private def u1:V:=[(elt 0xe4eb500ca8e7e954),0,0,0,0]
private def u2:V:=[(elt 0x60b3545d0fa0453e),0,0,0,0]
private def u3:V:=[(elt 0x5b97c47763182a81),0,0,0,0]
private def u4:V:=[(elt 0x57ae11b595aedc48),0,0,0,0]
private def u5:V:=[(elt 0x89ac285eb45d26d2),0,0,0,0]
private def u6:V:=[(elt 0xabe6d8e0784ce5e9),(elt 0xdaf1cc2a5f16f16a),0,0,0]
private def u7:V:=[(elt 0x2475e42db56f0e73),(elt 0xb5855f9da3357723),(elt 0x7cfe060822717ea9),0,0]
private def u8:V:=[(elt 0xe50fb9e2a4a1585f),(elt 0x2be213db1756462e),(elt 0xf2a8c4bbb914d834),(elt 0xc473151d1488429a),0]
private def u9:V:=[(elt 0x242a2b93ad08b51d),(elt 0xa6a2f7a37426c413),(elt 0x6ba50d780b6469e3),(elt 0x422babd720f6b4e6),0]
private def u10:V:=[(elt 0x572a9b3e30ef6c7b),(elt 0xe467e94f7af746fd),(elt 0xb8caa87f56d1ad28),(elt 0xdaf4b9bb132b95de),0]
private def u11:V:=[(elt 92055202510182831),(elt 0x6c99afaa4429a04c),(elt 0x8f588d50acee217),(elt 0xa0d327abee90c41d),0]
private def u12:V:=[(elt 0xcae13fee7303b66b),(elt 0xbd80dda78fbdb070),(elt 0xcb66d99cef01bae7),(elt 0x68356f992c36bbe),(elt 0x6c5321ca520e9006)]
private def u13:V:=[(elt 0x1126d9092fad66c7),(elt 0xa897fd335c5ed993),(elt 0xb6d747d3b90254bd),(elt 0xfdef2b24934ff66a),(elt 0x984a51d161c79e30)]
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
private def b0:V:=[0,0,(elt 0x2dcc58b0659dfe19),(elt 0x400df11c9a20b763),(elt 0x916af2110dd05fdc)]
private def c0:V:=[(elt 0xb5f83e10c18a9d7c),(elt 0x66546e87e07e6d43),(elt 0xb77dc3e675fe917),(elt 0x7187852a363fc36f),(elt 0xce80f6b67a4e1303)]
private def a1:V:=[0,1,0,0,0]
private def b1:V:=[0,0,(elt 0x564b44e6c88d97c1),(elt 0x274193e163326e0a),(elt 0x377897cdf6dd1577)]
private def c1:V:=[(elt 0x98af4255824af16f),(elt 0xa5ce4b72475147bd),(elt 0x3fd791249b5f4a49),(elt 0x14ba7e24fdf9f369),(elt 0x3c18c88b3f216cd4)]
private def a2:V:=[0,0,1,0,0]
private def b2:V:=[0,0,(elt 0x39d558becaa2d5),(elt 0xc9b3350347456d58),(elt 0x65d572d86fe1abfd)]
private def c2:V:=[(elt 0x9d55de189f82cecd),(elt 0x26f23f5a66873c9e),(elt 0xafc3ac1d52c6d499),(elt 0x22335227737d3418),(elt 0x862ef2d65bb15682)]
private def a3:V:=[0,0,0,1,0]
private def b3:V:=[0,0,(elt 0xfe7a019377a97ddf),(elt 0xf087ebf35b97dadc),(elt 0x18726dedcf53201)]
private def c3:V:=[(elt 0x5e4c6b85847b940e),(elt 0x5571285695b56b04),(elt 0xcc8ce20812ed0ccc),(elt 0xedd1b36660712731),(elt 0xaa87dcad8722b8c1)]
private def a4:V:=[0,0,0,0,1]
private def b4:V:=[0,0,(elt 0x564ef6d47ba2d27c),(elt 0x336e0fa9f807d5a2),(elt 0x9c4ca5f698901a61)]
private def c4:V:=[(elt 0xc4db27a53c61ab80),(elt 0xe8203e55c44e5ce2),(elt 0xeb23d448d8d76b82),(elt 0x21a85bab2269f49c),(elt 0xe0a428d7810354c4)]
private def a5:V:=[0,0,0,0,0]
private def b5:V:=[1,0,(elt 0xf488ae94a04c975c),(elt 0x878300788bed6b6f),(elt 0x6f52cb8abf118b65)]
private def c5:V:=[(elt 0xbe197b3995d84f0e),(elt 0x2e39b7f3b195e7c3),(elt 0xc5e19189c80695ae),(elt 0xe94f05cf79b37c46),(elt 0x9d7979b67f4c0292)]
private def a6:V:=[0,0,0,0,0]
private def b6:V:=[0,1,(elt 0x4a8f2f310678d854),(elt 0x8be409b907889418),(elt 0xfd4c83b18acc6b85)]
private def c6:V:=[(elt 0x7eee1e6be4f68e45),(elt 0xfff34955004f6968),(elt 0xd38a6201e9338391),(elt 0x861727492e88ba2e),(elt 0xd2e15b8ebd50ad74)]
private def Good (x y z:F)(w:List F)(a b c:V):Prop:=
 x*val η w a+y*val η (vp w 1) b+z*val η (vp w 2) c=0
private lemma conseq (U:F[X])(x y z:F)(a:linear η row21=U+C x*U^64+C y*U^128+C z*U^256)(bound:U.natDegree<16384):
 Good η x y z (vp (seed x y z) 6) a0 b0 c0 /\
 Good η x y z (vp (seed x y z) 6) a1 b1 c1 /\
 Good η x y z (vp (seed x y z) 6) a2 b2 c2 /\
 Good η x y z (vp (seed x y z) 6) a3 b3 c3 /\
 Good η x y z (vp (seed x y z) 6) a4 b4 c4 /\
 Good η x y z (vp (seed x y z) 6) a5 b5 c5 /\
 Good η x y z (vp (seed x y z) 6) a6 b6 c6:=by
 have b (j:ℕ) (lo:14<=j):atU U j=0:=by
  exact coeff_eq_zero_of_natDegree_lt (bound.trans_le (Nat.pow_le_pow_right (by decide:0<(2:ℕ)) lo))
 have zero:val η (seed x y z) nil5=0:=by simp [nil5,val,seed]
 have m:val η (coords x y z) e0=0:=by
  simp [e0,coords,seed,vp,val,CharTwo.add_self_eq_zero]
 have n:val η (coords x y z) e1=0:=by
  simp [e1,coords,seed,vp,val,CharTwo.add_self_eq_zero]
 have o:val η (coords x y z) e2=0:=by
  simp [e2,coords,seed,vp,val,CharTwo.add_self_eq_zero]
 have q:val η (coords x y z) e3=0:=by
  simp [e3,coords,seed,vp,val,CharTwo.add_self_eq_zero]
 have h4:atU U 4=val η (seed x y z) u4:=by
  rw[early η U x y z a 4 (by decide),show initial 4=u4 by decide +kernel]
 have h5:atU U 5=val η (seed x y z) u5:=by
  rw[early η U x y z a 5 (by decide),show initial 5=u5 by decide +kernel]
 have h6:atU U 6=val η (seed x y z) u6:=by
  rw[early η U x y z a 6 (by decide),show initial 6=u6 by decide +kernel]
 have h7:atU U 7=val η (seed x y z) u7:=by
  rw[early η U x y z a 7 (by decide),show initial 7=u7 by decide +kernel]
 have h8:atU U 8=val η (seed x y z) u8:=by
  rw[early η U x y z a 8 (by decide),show initial 8=u8 by decide +kernel]
 have h9:atU U 9=val η (seed x y z) u9:=by
  rw[early η U x y z a 9 (by decide),show initial 9=u9 by decide +kernel]
 have h10:atU U 10=val η (seed x y z) u10:=by
  rw[early η U x y z a 10 (by decide),show initial 10=u10 by decide +kernel]
 have h11:atU U 11=val η (seed x y z) u11:=by
  rw[early η U x y z a 11 (by decide),show initial 11=u11 by decide +kernel]
 have g:val η (coords x y z) f14=0:=by
  have h:=recurrence η U x y z a 14;rw[ite_eq_left (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at h
  norm_num only[Nat.reduceSub] at h;rw[h8,h7,h6,b 14 (by decide)] at h
  rw[f14,block_eval η x y z _ _ _ _ rfl rfl];exact h.symm
 have i:val η (coords x y z) f15=0:=by
  have h:=recurrence η U x y z a 15;rw[ite_eq_left (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at h
  norm_num only[Nat.reduceSub] at h;rw[h9,h8,h7,b 15 (by decide)] at h
  rw[f15,block_eval η x y z _ _ _ _ rfl rfl];exact h.symm
 have k:val η (coords x y z) f16=0:=by
  have h:=recurrence η U x y z a 16;rw[ite_eq_left (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at h
  norm_num only[Nat.reduceSub] at h;rw[h10,h9,h8,b 16 (by decide)] at h
  rw[f16,block_eval η x y z _ _ _ _ rfl rfl];exact h.symm
 have l:val η (coords x y z) f17=0:=by
  have h:=recurrence η U x y z a 17;rw[ite_eq_left (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at h
  norm_num only[Nat.reduceSub] at h;rw[h11,h10,h9,b 17 (by decide)] at h
  rw[f17,block_eval η x y z _ _ _ _ rfl rfl];exact h.symm
 have f:∀p∈[f14,f15,f16,f17,e0,e1,e2,e3],val η (coords x y z) p=0:=by
  simp only[List.mem_cons,List.not_mem_nil,or_false];rintro p (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  .exact g
  .exact i
  .exact k
  .exact l
  .exact m
  .exact n
  .exact o
  .exact q
 have r:atU U 12=val η (coords x y z) f12:=by
  have h:=recurrence η U x y z a 12;rw[ite_eq_left (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at h
  norm_num only[Nat.reduceSub] at h;rw[h6,h5,h4] at h;rw[f12,block_eval η x y z _ _ _ _ rfl rfl];exact h
 have h12:atU U 12=val η (seed x y z) u12:=by
  have h:=mix_ok η _ _ f [0,0,0,0,(elt 0xbd80dda78fbdb070),(elt 0xcb66d99cef01bae7),(elt 0x68356f992c36bbe),(elt 0x6c5321ca520e9006)];rw[show mix [0,0,0,0,(elt 0xbd80dda78fbdb070),(elt 0xcb66d99cef01bae7),(elt 0x68356f992c36bbe),(elt 0x6c5321ca520e9006)] [f14,f15,f16,f17,e0,e1,e2,e3]=A73.plus f12 (pad u12) by decide +kernel,vplus,pad_eq η _ _ _ _ rfl] at h
  exact r.trans (sumzero _ _ h)
 have s:atU U 13=val η (coords x y z) f13:=by
  have h:=recurrence η U x y z a 13;rw[ite_eq_left (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at h
  norm_num only[Nat.reduceSub] at h;rw[h7,h6,h5] at h;rw[f13,block_eval η x y z _ _ _ _ rfl rfl];exact h
 have h13:atU U 13=val η (seed x y z) u13:=by
  have h:=mix_ok η _ _ f [(elt 0x6c9ef879bd7ccb6),(elt 0xdd7c37f40c1a000f),(elt 0x61f88614f32d7cff),(elt 0x2f8acc6e61234bbf),(elt 0xa897fd335c5ed993),(elt 0xb6d747d3b90254bd),(elt 0xfdef2b24934ff66a),(elt 0x984a51d161c79e30)];rw[show mix [(elt 0x6c9ef879bd7ccb6),(elt 0xdd7c37f40c1a000f),(elt 0x61f88614f32d7cff),(elt 0x2f8acc6e61234bbf),(elt 0xa897fd335c5ed993),(elt 0xb6d747d3b90254bd),(elt 0xfdef2b24934ff66a),(elt 0x984a51d161c79e30)] [f14,f15,f16,f17,e0,e1,e2,e3]=A73.plus f13 (pad u13) by decide +kernel,vplus,pad_eq η _ _ _ _ rfl] at h
  exact s.trans (sumzero _ _ h)
 have t:val η (coords x y z) f18=0:=by
  have h:=recurrence η U x y z a 18;rw[ite_eq_left (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at h
  norm_num only[Nat.reduceSub] at h;rw[h12,h11,h10,b 18 (by decide)] at h
  rw[f18,block_eval η x y z _ _ _ _ rfl rfl];exact h.symm
 have v:val η (coords x y z) f19=0:=by
  have h:=recurrence η U x y z a 19;rw[ite_eq_left (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at h
  norm_num only[Nat.reduceSub] at h;rw[h13,h12,h11,b 19 (by decide)] at h
  rw[f19,block_eval η x y z _ _ _ _ rfl rfl];exact h.symm
 have w:val η (coords x y z) f20=0:=by
  have h:=recurrence η U x y z a 20;rw[ite_eq_left (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at h
  norm_num only[Nat.reduceSub] at h;rw[b 14 (by decide),h13,h12,b 20 (by decide)] at h
  rw[f20,block_eval η x y z _ _ _ _ rfl rfl,zero];exact h.symm
 have aa:val η (coords x y z) f21=0:=by
  have h:=recurrence η U x y z a 21;rw[ite_eq_left (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at h
  norm_num only[Nat.reduceSub] at h;rw[b 15 (by decide),b 14 (by decide),h13,b 21 (by decide)] at h
  rw[f21,block_eval η x y z _ _ _ _ rfl rfl,zero];exact h.symm
 have c:∀p∈[f14,f15,f16,f17,f18,f19,f20,f21,e0,e1,e2,e3],val η (coords x y z) p=0:=by
  simp only[List.mem_cons,List.not_mem_nil,or_false];rintro p (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  .exact g
  .exact i
  .exact k
  .exact l
  .exact t
  .exact v
  .exact w
  .exact aa
  .exact m
  .exact n
  .exact o
  .exact q
 have d:vp (vp (seed x y z) 6) 1=vp (seed x y z) 7:=by
  simp only[vp,List.map_map,Function.comp_def,<-pow_mul]
  rfl
 have e:vp (vp (seed x y z) 6) 2=vp (seed x y z) 8:=by
  simp only[vp,List.map_map,Function.comp_def,<-pow_mul]
  rfl
 refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
 .have h:=mix_ok η _ _ c [(elt 0x7fb7b13be653e203),(elt 0xee8c9aaa13a45c37),(elt 0x6e9ceb4e534f5ade),(elt 0x737de5051d713a20),(elt 0x91948f81658d4b92),(elt 0xaa8fc5950879908f),(elt 0x891843f40442cddb),(elt 0xa80941b938908af5),0,0,0,0]
  rw[show mix [(elt 0x7fb7b13be653e203),(elt 0xee8c9aaa13a45c37),(elt 0x6e9ceb4e534f5ade),(elt 0x737de5051d713a20),(elt 0x91948f81658d4b92),(elt 0xaa8fc5950879908f),(elt 0x891843f40442cddb),(elt 0xa80941b938908af5),0,0,0,0] [f14,f15,f16,f17,f18,f19,f20,f21,e0,e1,e2,e3]=nil5++a0++b0++c0 by decide +kernel,four η _ _ _ _ _ _ _ rfl rfl rfl,zero,zero_add] at h
  unfold Good;rw[d,e];exact h
 .have h:=mix_ok η _ _ c [(elt 0x34e5e6386b40777d),(elt 0x672860d1730aca81),(elt 0x6f9ed1d8c3770fef),(elt 0xca799d79ba2029d7),(elt 0xfc05ef6df9feed00),(elt 0xa8c70c2d3eee1759),(elt 0xab9d3b2fdb489d5),(elt 0x4528ad344fa3e75c),0,0,0,0]
  rw[show mix [(elt 0x34e5e6386b40777d),(elt 0x672860d1730aca81),(elt 0x6f9ed1d8c3770fef),(elt 0xca799d79ba2029d7),(elt 0xfc05ef6df9feed00),(elt 0xa8c70c2d3eee1759),(elt 0xab9d3b2fdb489d5),(elt 0x4528ad344fa3e75c),0,0,0,0] [f14,f15,f16,f17,f18,f19,f20,f21,e0,e1,e2,e3]=nil5++a1++b1++c1 by decide +kernel,four η _ _ _ _ _ _ _ rfl rfl rfl,zero,zero_add] at h
  unfold Good;rw[d,e];exact h
 .have h:=mix_ok η _ _ c [(elt 0x2e973ccbce4d06c7),(elt 0xac2550aac00fd312),(elt 0xfe54b69bef429a1f),(elt 0x2340584252fda126),(elt 0xc6e536208054cda1),(elt 0x242e7f04747b3342),(elt 0x9fea1857d42ddd11),(elt 0x5a64132aacbb4b72),0,0,0,0]
  rw[show mix [(elt 0x2e973ccbce4d06c7),(elt 0xac2550aac00fd312),(elt 0xfe54b69bef429a1f),(elt 0x2340584252fda126),(elt 0xc6e536208054cda1),(elt 0x242e7f04747b3342),(elt 0x9fea1857d42ddd11),(elt 0x5a64132aacbb4b72),0,0,0,0] [f14,f15,f16,f17,f18,f19,f20,f21,e0,e1,e2,e3]=nil5++a2++b2++c2 by decide +kernel,four η _ _ _ _ _ _ _ rfl rfl rfl,zero,zero_add] at h
  unfold Good;rw[d,e];exact h
 .have h:=mix_ok η _ _ c [(elt 0x40a14836805cec5),(elt 0xf3968009d39ee7d1),(elt 0xc1776593202a7407),(elt 0x180e4ed27fee141a),(elt 0x39729d9dbc2aea3),(elt 0xffec7c8d9f8ce3fe),(elt 0x6c33a9e2db8cba23),(elt 0xe502f0a779b44c7c),0,0,0,0]
  rw[show mix [(elt 0x40a14836805cec5),(elt 0xf3968009d39ee7d1),(elt 0xc1776593202a7407),(elt 0x180e4ed27fee141a),(elt 0x39729d9dbc2aea3),(elt 0xffec7c8d9f8ce3fe),(elt 0x6c33a9e2db8cba23),(elt 0xe502f0a779b44c7c),0,0,0,0] [f14,f15,f16,f17,f18,f19,f20,f21,e0,e1,e2,e3]=nil5++a3++b3++c3 by decide +kernel,four η _ _ _ _ _ _ _ rfl rfl rfl,zero,zero_add] at h
  unfold Good;rw[d,e];exact h
 .have h:=mix_ok η _ _ c [(elt 0x262d508630bc0afc),(elt 0x60c395129ec284f0),(elt 0x3dda68ab908bdd31),(elt 0x8515c2360a649dca),(elt 0x92466f7188460ce5),(elt 0x403ee0ceb972fe49),(elt 0x97993d26c57dcce1),(elt 0x7a59082fb68920f3),0,0,0,0]
  rw[show mix [(elt 0x262d508630bc0afc),(elt 0x60c395129ec284f0),(elt 0x3dda68ab908bdd31),(elt 0x8515c2360a649dca),(elt 0x92466f7188460ce5),(elt 0x403ee0ceb972fe49),(elt 0x97993d26c57dcce1),(elt 0x7a59082fb68920f3),0,0,0,0] [f14,f15,f16,f17,f18,f19,f20,f21,e0,e1,e2,e3]=nil5++a4++b4++c4 by decide +kernel,four η _ _ _ _ _ _ _ rfl rfl rfl,zero,zero_add] at h
  unfold Good;rw[d,e];exact h
 .have h:=mix_ok η _ _ c [(elt 0x3871c45b8035e20),(elt 0xaa00447e9cceb77),(elt 0xead62de093786da2),(elt 0xd2073d715e836ba3),(elt 0x35543d4ec0a569c6),(elt 0x42aedc0cbfcf3deb),(elt 0xd874b18a519eca41),(elt 0xefd7911dad68d55b),0,0,0,0]
  rw[show mix [(elt 0x3871c45b8035e20),(elt 0xaa00447e9cceb77),(elt 0xead62de093786da2),(elt 0xd2073d715e836ba3),(elt 0x35543d4ec0a569c6),(elt 0x42aedc0cbfcf3deb),(elt 0xd874b18a519eca41),(elt 0xefd7911dad68d55b),0,0,0,0] [f14,f15,f16,f17,f18,f19,f20,f21,e0,e1,e2,e3]=nil5++a5++b5++c5 by decide +kernel,four η _ _ _ _ _ _ _ rfl rfl rfl,zero,zero_add] at h
  unfold Good;rw[d,e];exact h
 .have h:=mix_ok η _ _ c [(elt 0x72fe93366992ad2b),(elt 0xe1603f2b9b423bed),(elt 0xaf73a5f08c92266b),(elt 0x7b2ada4886304397),(elt 0x58349aeb3a97bfeb),(elt 0xf4b5b6709f40ade3),(elt 0xd36c02d365c6ac9c),(elt 0xbb7275bbb0ac107b),0,0,0,0]
  rw[show mix [(elt 0x72fe93366992ad2b),(elt 0xe1603f2b9b423bed),(elt 0xaf73a5f08c92266b),(elt 0x7b2ada4886304397),(elt 0x58349aeb3a97bfeb),(elt 0xf4b5b6709f40ade3),(elt 0xd36c02d365c6ac9c),(elt 0xbb7275bbb0ac107b),0,0,0,0] [f14,f15,f16,f17,f18,f19,f20,f21,e0,e1,e2,e3]=nil5++a6++b6++c6 by decide +kernel,four η _ _ _ _ _ _ _ rfl rfl rfl,zero,zero_add] at h
  unfold Good;rw[d,e];exact h
private abbrev Trip:=V × V × V
private def see (v:List F)(q:F)(r:Trip):F:=
 val η v r.1+val η (vp v 1) r.2.1+q*val η (vp v 2) r.2.2
private def shift (r:Trip)(j:ℕ):Trip:=(times r.1 j,times r.2.1 j,times r.2.2 j)
private lemma iter (v:List F)(j k:ℕ):vp (vp v j) k=vp v (j+k):=by simp only[vp,List.map_map,Function.comp_def,<-pow_mul,pow_add]
private lemma eval_shift (v:List F)(q:F)(r:Trip)(j:ℕ):
 see η (vp v j) (q^(2^j)) (shift r j)=(see η v q r)^(2^j):=by
 unfold see shift;dsimp only;rw[iter,iter,Nat.add_comm j 1,Nat.add_comm j 2,<-iter,<-iter];unfold vp times;rw[vpow,vpow,vpow,add_pow_char_pow _ _ 2 j,add_pow_char_pow _ _ 2 j,mul_pow]
private def triMix (rows:List Trip)(w:V):Trip:=
 (mix w (rows.map Prod.fst),mix w (rows.map (fun r=>r.2.1)),mix w (rows.map (fun r=>r.2.2)))
private lemma tri_ok (v:List F)(q:F)(rows:List Trip)(c:∀r∈rows,see η v q r=0)(w:V):see η v q (triMix rows w)=0:=by
 induction rows generalizing w with
 | nil=>cases w <;> simp [see,triMix,mix,val]
 | cons r rs ih=>
   cases w with
   | nil=>simp [see,triMix,mix,val]
   | cons a w=>
    have d:=c r (by simp)
    have b:=ih (fun t ht=>c t (by simp [ht])) w
    simp only[see,triMix,List.map_cons,mix,vplus,vsc] at d b ⊢;linear_combination η a * d + b
private def evs (v:List F)(q:F) : List V -> F
 | []=>0
 | r::rs=>val η v r+q*evs v q rs
private def poly (v:List F)(q b:F)(a:List Trip):F:=
 evs η v q (a.map Prod.fst) + evs η (vp v 1) q (a.map (fun r=>r.2.1)) +
 b*evs η (vp v 2) q (a.map (fun r=>r.2.2))
private lemma poly_ok (v:List F)(q b:F)(rows:List Trip)(c:∀r∈rows,see η v b r=0)(a:List V):
 poly η v q b (a.map (triMix rows))=0:=by
 induction a with
 | nil=>simp [poly,evs]
 | cons r rs ih=>
  have h:=tri_ok η v b rows c r;simp only[poly,List.map_cons,evs,see] at ih h ⊢;linear_combination h+q*ih
private def pplus:List V -> List V -> List V
 | [],w=>w
 | a::as,[]=>a::as
 | a::as,b::bs=>A73.plus a b::pplus as bs
private lemma evs_plus (v:List F)(q:F)(p r:List V):
 evs η v q (pplus p r)=evs η v q p+evs η v q r:=by
 induction p generalizing r with
 | nil=>simp [evs,pplus]
 | cons a p ih=>
   cases r with
   | nil=>simp [evs,pplus]
   | cons b r=>rw[pplus,evs,evs,evs,vplus,ih];ring
private lemma evs_pad (v:List F)(q:F)(p:List V)(j:ℕ):
 evs η v q (List.replicate j []++p)=q^j*evs η v q p:=by
 induction j with
 | zero=>simp
 | succ j ih=>rw[List.replicate_succ,List.cons_append,evs,ih,pow_succ];cases v <;> simp [val] <;> ring
private lemma evs_zero (v:List F)(q:F)(p:List V)(h:∀r∈p,r=nil5\/r=[]):
 evs η v q p=0:=by
 have e:val η v nil5=0:=by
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
   .exact e
   cases v <;> rfl
private def col (p:List Trip)(i:ℕ):List V:=
 match i with
 | 0=>p.map Prod.fst
 | 1=>p.map (fun r=>r.2.1)
 | _=>p.map (fun r=>r.2.2)
private lemma transport (v:List F)(q:F)(rows:List Trip)(h:∀r∈rows,see η v q r=0)(j:ℕ)(w:List V)(p:List Trip)(a:p=w.map (triMix (rows.map (fun r=>shift r j)))):
 evs η (vp v j) q (col p 0)+evs η (vp v (j+1)) q (col p 1)+
 q^(2^j)*evs η (vp v (j+2)) q (col p 2)=0:=by
 have b:∀t∈rows.map (fun r=>shift r j),see η (vp v j) (q^(2^j)) t=0:=by
  intro t h0;obtain ⟨u,hu,eq⟩:=List.mem_map.mp h0;rw[<-eq,eval_shift,h u hu,zero_pow (by positivity)]
 rw[a,<-iter,<-iter];exact poly_ok η (vp v j) q _ _ b w
private def jet0:List Trip:=[(a0,b0,c0),(a1,b1,c1),(a2,b2,c2),(a3,b3,c3),(a4,b4,c4),(a5,b5,c5),(a6,b6,c6)]
private def uA0P:List V:=[[1,0,0,0,0,(elt 0x9955679d4f83419a),(elt 0x26bc69b195261ae3)],[0,0,0,0,0,(elt 0xa148951cb3cdd914),(elt 0x555331e404102f68)],[0,0,0,0,0,(elt 0x51927b364a21e5b8),(elt 0x47b9bade8e393e32)],[0,0,0,0,0,(elt 0x21f51da4b2f18c47),(elt 0xa38ab30b93f4981a)]]
private def uA0X:List Trip:=[([1,0,0,0,0],[(elt 0x9955679d4f83419a),(elt 0x26bc69b195261ae3),(elt 0x43cba81ff0b2bbb8),(elt 0x3f5846c05000e993),(elt 0xc744a5b701c66310)],[(elt 0xa1cc7e950fceea1a),(elt 0x7710596a434ca6c7),(elt 0xe053705454de6df2),(elt 0x988c245c526971d7),(elt 0xfb5c226054bb3d26)]),([0,0,0,0,0],[(elt 0xa148951cb3cdd914),(elt 0x555331e404102f68),(elt 0x6970bf91edd50002),(elt 0x1b2418a9c3aad6a),(elt 0x19e62e3e46d81158)],[(elt 0x679f8763e901d79c),(elt 0x306f5381ce961711),(elt 0xfbc4ae9d0bbb6ee0),(elt 0xbbc08267c1b903e4),(elt 0xef4c01b387419a0)]),([0,0,0,0,0],[(elt 0x51927b364a21e5b8),(elt 0x47b9bade8e393e32),(elt 0xcca90e7d601a2d46),(elt 0xe903fc7c952758a),(elt 0x3fd73d9e448cb1dd)],[(elt 0xea46a0a5902e13d2),(elt 0x26351e3537121129),(elt 0xe3c97635429823d7),(elt 0xe792cb33977336b3),(elt 0x24f0a5f5f24ecb1b)]),([0,0,0,0,0],[(elt 0x21f51da4b2f18c47),(elt 0xa38ab30b93f4981a),(elt 0x46d19abd9cf535c4),(elt 0x48da538c4437ca9c),(elt 0x25cfb3092e89e944)],[(elt 0x4ddbb9932087d107),(elt 0x2168cd2a639a278e),(elt 0xd9d5f5cf3b265f17),(elt 0x4c90a6201830b79e),(elt 0x13fb92c966396228)])]
private lemma uCPj:uA0X=uA0P.map (triMix (jet0.map (fun r=>shift r 0))):=by decide +kernel
private def uA0Q:List V:=[[0,0,0,0,0,(elt 0x9b7e561d720943ed),(elt 0x48e75056ce96608a)],[0,0,0,0,0,(elt 0xa889ab1f485be78),(elt 0x4afdd563ab3e9836)],[0,0,0,0,0,(elt 0x20624a95a5678683),(elt 0x558658d893d17f91)],[0,0,0,0,0,(elt 0xfe3f82849cb17d4b),(elt 0xee12c969ff7a87ec)]]
private def uA0Y:List Trip:=[([0,0,0,0,0],[(elt 0x9b7e561d720943ed),(elt 0x48e75056ce96608a),(elt 0x6ab8d47f5de18a34),(elt 0x62853fa1cf1adda6),(elt 0x970e2b657e11b334)],[(elt 0xc9726df7481fc13f),(elt 0xb4890a37a4e40750),(elt 0xb24025b81337a691),(elt 0x9e14a8519aec0d45),(elt 0xf823e9a5e215268b)]),([0,0,0,0,0],[(elt 0xa889ab1f485be78),(elt 0x4afdd563ab3e9836),(elt 0x64aefa173959627b),(elt 0x294c7d7268e90b5c),(elt 0xaccefc2fccd5378b)],[(elt 0x5ac23c75a2ff11ea),(elt 0x6369bcb777f0ca57),(elt 0x91f6cc0bca9258b8),(elt 0xb2060c5b80a010de),(elt 0x6de77d2fe8e77a2d)]),([0,0,0,0,0],[(elt 0x20624a95a5678683),(elt 0x558658d893d17f91),(elt 0x5312941b40cdd07d),(elt 0xf15f06e6a3ac909d),(elt 0x219072ffb06e3d0e)],[(elt 0x2e3b8705a6b53b60),(elt 0x1b83705941b15eaa),(elt 0xe1da4ad4e3010aaa),(elt 0x6b13175bf334ebd5),(elt 0x56b71b0952aef4f4)]),([0,0,0,0,0],[(elt 0xfe3f82849cb17d4b),(elt 0xee12c969ff7a87ec),(elt 0x871458935bce28a0),(elt 0x9d0cff823d3a01a2),(elt 0xa009426eac46885e)],[(elt 0xfa506e64ce5a4f25),(elt 0x8c5a8c662b5f6df),(elt 0x4755c2f8a11b5e64),(elt 0x64fec5b9c8cba4b9),(elt 0x3f2ed8f765d92047)])]
private lemma uCPk:uA0Y=uA0Q.map (triMix (jet0.map (fun r=>shift r 0))):=by decide +kernel
private def uA0R:List V:=[[0,0,0,0,0,(elt 0x6651da700dfe5802),(elt 0xefeb6df08ba8bb2c)],[0,0,0,0,0,(elt 0x36dda9370d1cda66),(elt 0xfd739e6cc5cc0f49)],[0,0,0,0,0,(elt 0xba703a6a04d5bcf3),(elt 0xf6e56476b7cd1a1d)],[0,0,0,0,0,(elt 0xbcc6c9ae1b0db9ec),(elt 0x70826471b6eda2e9)]]
private def uA0Z:List Trip:=[([0,0,0,0,0],[(elt 0x6651da700dfe5802),(elt 0xefeb6df08ba8bb2c),(elt 0x697dfb11fb0b80a6),(elt 0xbd1a6998963f2f2),(elt 0xb9afb04a015bea5d)],[(elt 0x5e10e9185eef18be),(elt 0xf6754fea9b80c783),(elt 0xe499db3cc985b3c7),(elt 0x107729822752f294),(elt 0xfc1ed1e6a89afcfd)]),([0,0,0,0,0],[(elt 0x36dda9370d1cda66),(elt 0xfd739e6cc5cc0f49),(elt 0x92b824f478bce083),(elt 0x59e9f28fa2019b34),(elt 0x93e2794b7fe9482)],[(elt 0x786a18db4865953),(elt 0x592b161a3db110d1),(elt 0xac4cf5e93d6b6a31),(elt 0x5acabb9dec101e0c),(elt 0xe9e848d3dc9803cc)]),([0,0,0,0,0],[(elt 0xba703a6a04d5bcf3),(elt 0xf6e56476b7cd1a1d),(elt 0x79d02afefe7008c),(elt 0x84d586dfee767cec),(elt 0xde618eff387e2931)],[(elt 0xe9005e7417f8ce5c),(elt 0xea2a7974386f7fa6),(elt 0x28c9c29b0ad73274),(elt 0x8a240b52ff071c6),(elt 0xae53959238fa85c)]),([0,0,0,0,0],[(elt 0xbcc6c9ae1b0db9ec),(elt 0x70826471b6eda2e9),(elt 0xf23081dfb636615e),(elt 0x366b577993cb956d),(elt 0x16f3444e83a920f0)],[(elt 0xafa968348a83ea9b),(elt 0x9786f6b013226bc7),(elt 0x1b7a19207418643),(elt 0x688d65150ea45ca3),(elt 0x59618611686af4f6)])]
private lemma uCPl:uA0Z=uA0R.map (triMix (jet0.map (fun r=>shift r 0))):=by decide +kernel
private def uA0S:List V:=[[0,0,0,0,0,(elt 0x79da861f05cdea10),(elt 0x95326e0516e066b8)],[0,0,0,0,0,(elt 0x64fbf6d29d76ce7b),(elt 0xd815198c5003c4a8)],[0,0,0,0,0,(elt 0xa3eee157b3f990b9),(elt 0x95c583fcda3c5422)],[0,0,0,0,0,(elt 0x71cab67bcd8fc49f),(elt 0xb030ca84df00662e)]]
private def uA0a:List Trip:=[([0,0,0,0,0],[(elt 0x79da861f05cdea10),(elt 0x95326e0516e066b8),(elt 0x501fe6a213d3b211),(elt 0xb85e95f73d945887),(elt 0x4f3786997b641c8b)],[(elt 0xe3733998e6a41bf8),(elt 0x538c1526e39c2d38),(elt 0xcedf3918350999aa),(elt 0xb5c4307208daf5e6),(elt 0x5f6478b6b8e41b5f)]),([0,0,0,0,0],[(elt 0x64fbf6d29d76ce7b),(elt 0xd815198c5003c4a8),(elt 0xe07eecbc96b5dfb0),(elt 0xd665c195a5ecf6e3),(elt 0x1fa29704142eb664)],[(elt 0x9de64797ce8bff2d),(elt 0x41e563ee4878ed83),(elt 0x815dd8e821d67ed9),(elt 0xb6da427114ea8ed),(elt 0x19fc862c4ab51a7f)]),([0,0,0,0,0],[(elt 0xa3eee157b3f990b9),(elt 0x95c583fcda3c5422),(elt 0x4ece423f215f619f),(elt 0x70ad6616db82d0ba),(elt 0xc4c69d2dda18ff6f)],[(elt 0x406857d6d21b9c83),(elt 0x2c00cf2aebd1315d),(elt 0x10b8f70f67879a43),(elt 0x8def2c9455719f41),(elt 0x8b4b44fe56e74efb)]),([0,0,0,0,0],[(elt 0x71cab67bcd8fc49f),(elt 0xb030ca84df00662e),(elt 0xfa02239f0687ac86),(elt 0x52e00b1a9e1e734a),(elt 0x96aeccf78b42da2)],[(elt 0x5d1fac7fc9eb0355),(elt 0x120ff5d39e7e0bd7),(elt 0x91e80cb2a6b91ec8),(elt 0x56a78435d62c8ea9),(elt 0x30f8cec3c3dfec2)])]
private lemma uCPm:uA0a=uA0S.map (triMix (jet0.map (fun r=>shift r 0))):=by decide +kernel
private def uA0T:List V:=[[0,0,0,0,0,(elt 0x6e8ee6bcb7d389f9),(elt 0x213959a6dddca558)],[0,0,0,0,0,(elt 0xf5ab195aad39f40c),(elt 0x64156e54f9209347)],[0,0,0,0,0,(elt 0x90df2a487f424396),(elt 0xee9e2bd845a7b474)],[0,0,0,0,0,(elt 0x1cabf719f4d4c685),(elt 0xe2eb3a1f08393389)]]
private def uA0b:List Trip:=[([0,0,0,0,0],[(elt 0x6e8ee6bcb7d389f9),(elt 0x213959a6dddca558),(elt 0xdf738954a2327281),(elt 0xb55e5889d6492e4e),(elt 0xeb2acddd88956a37)],[(elt 0x68161069b5520377),(elt 0x3887cf3cbbfa81c0),(elt 0x3257759ab260c8b7),(elt 0x3b85adb233e58710),(elt 0xa0413920054d42ff)]),([0,0,0,0,0],[(elt 0xf5ab195aad39f40c),(elt 0x64156e54f9209347),(elt 0xcf66fea90d678921),(elt 0xe21d763d344c2012),(elt 0xc066ab77dec7a5d2)],[(elt 0xd1ffdcdf7b227ec2),(elt 0xf5f593d7e475a380),(elt 0xe3be3fc2aa54ec62),(elt 0x6cdb212370124ed),(elt 0xcbc4be3d91d3f879)]),([0,0,0,0,0],[(elt 0x90df2a487f424396),(elt 0xee9e2bd845a7b474),(elt 0x3af931f224a8251d),(elt 0xafe6864143c94818),(elt 0xe4b1df1a32947310)],[(elt 0x52e8281e352a9202),(elt 0xcb97c76c9b2a8700),(elt 0x600550e7deb1352b),(elt 0x3459a56cbc2a923b),(elt 0xceb32899c2448080)]),([0,0,0,0,0],[(elt 0x1cabf719f4d4c685),(elt 0xe2eb3a1f08393389),(elt 0xe333fdeb45d1151a),(elt 0x5eea04c71307c477),(elt 0xa55ee43b673c9932)],[(elt 0xd8b71deaa2bc0570),(elt 0x5014dcedcecc36ba),(elt 0x75beb3c6fe070718),(elt 0x55363376890cef95),(elt 87658567045273888)])]
private lemma uCPn:uA0b=uA0T.map (triMix (jet0.map (fun r=>shift r 0))):=by decide +kernel
private def uA0U:List V:=[[0,0,0,0,0,(elt 0x80a00b1a850b9497),(elt 0x31cc44356e7c98db)],[0,0,0,0,0,(elt 0xad8fce10aca0b053),(elt 0x686a4a00846faa84)],[0,0,0,0,0,(elt 0x29fd4bf6fd6443c9),(elt 0x74dc17fa6d84e14)],[0,0,0,0,0,(elt 0x9fd39332b7a031b6),(elt 0xef96a135b556c21a)]]
private def uA0c:List Trip:=[([0,0,0,0,0],[(elt 0x80a00b1a850b9497),(elt 0x31cc44356e7c98db),(elt 0x22ede108e7cc8374),(elt 0x5f2ca2ba5644ac31),(elt 0x2eb49b93f88c60e5)],[(elt 0x3cdf20c5f830c8ec),(elt 0x1e06d5b84e929bdb),(elt 0xf6ed9eb648ff2223),(elt 0xaa047bc4d045e8ca),(elt 0x58072ed582cdcec7)]),([0,0,0,0,0],[(elt 0xad8fce10aca0b053),(elt 0x686a4a00846faa84),(elt 0x3f14616be6a69948),(elt 0x35e4feef0730e733),(elt 0x3f94eba065b5a45c)],[(elt 0xe67c86ebe631d02f),(elt 965450019243793),(elt 0x4876a712a1550f38),(elt 0xc6599163a23d9027),(elt 0x375ee12c188bc435)]),([0,0,0,0,0],[(elt 0x29fd4bf6fd6443c9),(elt 0x74dc17fa6d84e14),(elt 0x19e5e04afcef9753),(elt 0x8be390170f0fa75f),(elt 0x55ca8df88cc684b9)],[(elt 0x8dfa6a0ec2ece6c),(elt 0xf7fdbf3fd2666175),(elt 0x2e1ed585b3733f06),(elt 0x7c7f68472770a6ed),(elt 0xdafc83c6a0592982)]),([0,0,0,0,0],[(elt 0x9fd39332b7a031b6),(elt 0xef96a135b556c21a),(elt 0xc790e4be8427f4e7),(elt 0xf7bedec88c195b98),(elt 0xa22514bad8d192c4)],[(elt 0xaff4d254c4aca149),(elt 0xc9938713f4fc8176),(elt 0xcb4932b56e6f0843),(elt 0x156048cd13862f26),(elt 0xdb61dd6f98fc5a94)])]
private lemma uCPo:uA0c=uA0U.map (triMix (jet0.map (fun r=>shift r 0))):=by decide +kernel
private def uA0V:List V:=[[0,0,0,0,0,(elt 0x9d90caeae45d2e3c),(elt 0x199e02b0bdb060c)],[0,0,0,0,0,(elt 0x69a27cb1ede53a15),(elt 0xf313174dccba6495)],[0,0,0,0,0,(elt 0xde07539188ecee9f),(elt 0x702dda506a65f49a)],[0,0,0,0,0,(elt 0xd99943639ed44999),(elt 0xe9789964db46ed)]]
private def uA0d:List Trip:=[([0,0,0,0,0],[(elt 0x9d90caeae45d2e3c),(elt 0x199e02b0bdb060c),(elt 0x1d6fa7c906df20d5),(elt 0x430871053be1f51),(elt 0xc7fa06fd5423726a)],[(elt 0x746ba84529ee7c68),(elt 0x6b46810662e3854e),(elt 0x510ba9a6fd4dfb42),(elt 0x4735634bef6c518f),(elt 0x5a017fd85d43ac66)]),([0,0,0,0,0],[(elt 0x69a27cb1ede53a15),(elt 0xf313174dccba6495),(elt 0xfec17121246baf1d),(elt 0x6a2a6aea51abf9ab),(elt 0x3d424a0cd84ca6f0)],[(elt 0xec099542f0e6a169),(elt 0xe563d37f6f81c15d),(elt 0xbaafaf76743ae63c),(elt 0x9d9f3ed95efb18c5),(elt 0x29b390a4b9b70a90)]),([0,0,0,0,0],[(elt 0xde07539188ecee9f),(elt 0x702dda506a65f49a),(elt 0x44a558a85f8d3d3d),(elt 0xd077d9b347475253),(elt 0xf3b9d5f2348471df)],[(elt 0x977edca5d0687b74),(elt 0x6d5013e498d39190),(elt 0xc917a9fdfa05557f),(elt 0xa9ea51759eb0cb45),(elt 0xf200dcad19394446)]),([0,0,0,0,0],[(elt 0xd99943639ed44999),(elt 0xe9789964db46ed),(elt 0x5c29244d749750e6),(elt 0x43dc547188a3e305),(elt 0x72327098734fbac4)],[(elt 0x704848ec2243ff5),(elt 0x825aeb420b823c6d),(elt 0x82dac4f3ff907504),(elt 0x64b9d4e40a0f34fe),(elt 0x641a888611ed7522)])]
private lemma uCPp:uA0d=uA0V.map (triMix (jet0.map (fun r=>shift r 0))):=by decide +kernel
private def uA0W:List V:=[[0,0,0,0,0,(elt 0x9241eff66b1e9e40),(elt 0x130c478b18082698)],[0,0,0,0,0,(elt 0x87a3093a67f620c6),(elt 0x29d980bc81d3a8e8)],[0,0,0,0,0,(elt 0x84f8ad0e880982e3),(elt 0xca5b859bcfa7687e)]]
private def uA0e:List Trip:=[([0,0,0,0,0],[(elt 0x9241eff66b1e9e40),(elt 0x130c478b18082698),(elt 0x2c201b2a27f12725),(elt 0x71bb8f1ef2ed565a),(elt 0xe9bbbfeac85c03c6)],[(elt 0x47501d9171420be7),(elt 0xbc771a686121a59),(elt 0x5de469ed301ec188),(elt 0xfbdcd91990719d2d),(elt 0xca27ca4e4c4e0430)]),([0,0,0,0,0],[(elt 0x87a3093a67f620c6),(elt 0x29d980bc81d3a8e8),(elt 0x9edf3e288c9d9ac4),(elt 0xce1e70a583d04868),(elt 0xccbf8ad63c7c3062)],[(elt 0x450e1b3dc731be3c),(elt 0x7707cf68346d9db1),(elt 0xc145bbda88078ebd),(elt 0xa7bef883e849270e),(elt 0x7456f1f508e39f05)]),([0,0,0,0,0],[(elt 0x84f8ad0e880982e3),(elt 0xca5b859bcfa7687e),(elt 0xfc2d2630c521d5dd),(elt 0x499c4b773642dcff),(elt 0x47c56f32579230d2)],[(elt 0xade89ebe293aab1c),(elt 0x5d853abc1f237bf0),(elt 0x30dbe85ae41c0c8e),(elt 0x466e80feb77e531d),(elt 0x4be8652052272489)])]
private lemma uCPq:uA0e=uA0W.map (triMix (jet0.map (fun r=>shift r 0))):=by decide +kernel
private def uA0f:List V:=uA0P++uA0Q++uA0R++uA0S++uA0T++uA0U++uA0V++uA0W
private def jet0x0:List Trip:=uA0X++uA0Y++uA0Z++uA0a++uA0b++uA0c++uA0d++uA0e
private lemma uCPi:jet0x0=uA0f.map (triMix (jet0.map (fun r=>shift r 0))):=by simp only[jet0x0,uA0f,List.map_append,uCPj,uCPk,uCPl,uCPm,uCPn,uCPo,uCPp,uCPq]
private def uA0g:List V:=[[(elt 0x9955679d4f83419a),(elt 0x26bc69b195261ae3),(elt 0x43cba81ff0b2bbb8),(elt 0x3f5846c05000e993),(elt 0xc744a5b701c66310),(elt 0x7050008a05553592),(elt 0xaf3bde3809312726)],[(elt 0xa148951cb3cdd914),(elt 0x555331e404102f68),(elt 0x6970bf91edd50002),(elt 0x1b2418a9c3aad6a),(elt 0x19e62e3e46d81158),(elt 0xe4a14f9b825d36e1),(elt 0xccfce58d6f561020)],[(elt 0x51927b364a21e5b8),(elt 0x47b9bade8e393e32),(elt 0xcca90e7d601a2d46),(elt 0xe903fc7c952758a),(elt 0x3fd73d9e448cb1dd),(elt 0x400683ebecd8764),(elt 0xf0b8b9fcf441f29d)],[(elt 0x21f51da4b2f18c47),(elt 0xa38ab30b93f4981a),(elt 0x46d19abd9cf535c4),(elt 0x48da538c4437ca9c),(elt 0x25cfb3092e89e944),(elt 0x10f2c46f595dd7df),(elt 0x859d0f02b515befd)]]
private def uA0o:List Trip:=[([(elt 0x9955679d4f83419a),(elt 0x26bc69b195261ae3),(elt 0x43cba81ff0b2bbb8),(elt 0x3f5846c05000e993),(elt 0xc744a5b701c66310)],[(elt 0x7050008a05553592),(elt 0xaf3bde3809312726),(elt 0x9b44dc4f06aed72f),(elt 0xe5b686346b36a778),(elt 0x1948af5c985924b5)],[(elt 0xe5001dc396175cb2),(elt 0x20e78540594bfd39),(elt 0xd7691df532aeaa06),(elt 0x8359eb736f8fcd59),(elt 0x1bb5bb9cde941f5f)]),([(elt 0xa148951cb3cdd914),(elt 0x555331e404102f68),(elt 0x6970bf91edd50002),(elt 0x1b2418a9c3aad6a),(elt 0x19e62e3e46d81158)],[(elt 0xe4a14f9b825d36e1),(elt 0xccfce58d6f561020),(elt 0x2cc13e348c4bec67),(elt 0x659af79446286896),(elt 0xa3c4fd1a2ee68a)],[(elt 0xd84cf2cf9da65e10),(elt 0xc8432a3667deb996),(elt 0x7403c730669ba952),(elt 0xcdbc726e8fa7406c),(elt 0xffbccc05759ff855)]),([(elt 0x51927b364a21e5b8),(elt 0x47b9bade8e393e32),(elt 0xcca90e7d601a2d46),(elt 0xe903fc7c952758a),(elt 0x3fd73d9e448cb1dd)],[(elt 0x400683ebecd8764),(elt 0xf0b8b9fcf441f29d),(elt 0xdb7d8d7b56f9a1e6),(elt 0x6f9240746d241488),(elt 0x7e2f2006bcf32bc5)],[(elt 0x8f5b988961769236),(elt 0x6504d0221559891),(elt 0xa8f61c10df04c3c3),(elt 0x75f9c47fedecf08c),(elt 0x19785288bb44f30d)]),([(elt 0x21f51da4b2f18c47),(elt 0xa38ab30b93f4981a),(elt 0x46d19abd9cf535c4),(elt 0x48da538c4437ca9c),(elt 0x25cfb3092e89e944)],[(elt 0x10f2c46f595dd7df),(elt 0x859d0f02b515befd),(elt 0xe939e5e4466df85d),(elt 0x7d3adc314122c91a),(elt 0xbdaf1343b85e6133)],[(elt 0x25705f965162a715),(elt 0x6a88846fd1b719fc),(elt 0x339af08d5ce6d983),(elt 0x66b11deca31164c6),(elt 0x2599a9805d9a194d)])]
private lemma uCPs:uA0o=uA0g.map (triMix (jet0.map (fun r=>shift r 1))):=by decide +kernel
private def uA0h:List V:=[[(elt 0x9b7e561d720943ed),(elt 0x48e75056ce96608a),(elt 0x6ab8d47f5de18a34),(elt 0x62853fa1cf1adda6),(elt 0x970e2b657e11b334),(elt 0x7dcfe25419a9a650),(elt 0xc2822df64848b66d)],[(elt 0xa889ab1f485be78),(elt 0x4afdd563ab3e9836),(elt 0x64aefa173959627b),(elt 0x294c7d7268e90b5c),(elt 0xaccefc2fccd5378b),(elt 0x71e130cfe4bbab7d),(elt 0x4d8da35b4ee0a0d5)],[(elt 0x20624a95a5678683),(elt 0x558658d893d17f91),(elt 0x5312941b40cdd07d),(elt 0xf15f06e6a3ac909d),(elt 0x219072ffb06e3d0e),(elt 0x336cc610411db6e),(elt 0x1003a7786b0108e0)],[(elt 0xfe3f82849cb17d4b),(elt 0xee12c969ff7a87ec),(elt 0x871458935bce28a0),(elt 0x9d0cff823d3a01a2),(elt 0xa009426eac46885e),(elt 0x8c737c8278bfcc5c),(elt 0x502e4a8ca9685b61)]]
private def uA0p:List Trip:=[([(elt 0x9b7e561d720943ed),(elt 0x48e75056ce96608a),(elt 0x6ab8d47f5de18a34),(elt 0x62853fa1cf1adda6),(elt 0x970e2b657e11b334)],[(elt 0x7dcfe25419a9a650),(elt 0xc2822df64848b66d),(elt 0x4299f8131b49107e),(elt 0x3c44900b17cbfe49),(elt 0xd2e92fe4b08f048f)],[(elt 0x4e0b571888418819),(elt 0xde5cd5957449e9ac),(elt 0x18bd93b032702e8f),(elt 0x4b9da3cc8c87207f),(elt 0xb8fdc2841f00715f)]),([(elt 0xa889ab1f485be78),(elt 0x4afdd563ab3e9836),(elt 0x64aefa173959627b),(elt 0x294c7d7268e90b5c),(elt 0xaccefc2fccd5378b)],[(elt 0x71e130cfe4bbab7d),(elt 0x4d8da35b4ee0a0d5),(elt 0x77e7778144a180ce),(elt 0x3b01822067a88aa3),(elt 0x3fa28816aac2e15d)],[(elt 0x7695bb8b957e0043),(elt 0xedb1e71e5ca8bbca),(elt 0xa2ed911102ec60d3),(elt 0x9d9651568e9a9f9d),(elt 0x7a86eb7ce8d35250)]),([(elt 0x20624a95a5678683),(elt 0x558658d893d17f91),(elt 0x5312941b40cdd07d),(elt 0xf15f06e6a3ac909d),(elt 0x219072ffb06e3d0e)],[(elt 0x336cc610411db6e),(elt 0x1003a7786b0108e0),(elt 0x8f3e0d9e1b025c1e),(elt 0xdfac446b8669decd),(elt 0x3a9a6f16a7abdc41)],[(elt 0x9bcd4cd41f3b1086),(elt 0xc842fed2f18242a0),(elt 0xa4b36a5cc17d0099),(elt 0x3e0de353c986296),(elt 0xa8db10bae18f1d30)]),([(elt 0xfe3f82849cb17d4b),(elt 0xee12c969ff7a87ec),(elt 0x871458935bce28a0),(elt 0x9d0cff823d3a01a2),(elt 0xa009426eac46885e)],[(elt 0x8c737c8278bfcc5c),(elt 0x502e4a8ca9685b61),(elt 0xf1d2073a61f621a9),(elt 0x411004870eb559c2),(elt 0xb8e49d64e3948faa)],[(elt 0x3f0ee236903ba07b),(elt 0xafc5cbcf3a9b4656),(elt 0xc691a9f38b382ba8),(elt 0xe1711d3eda54432d),(elt 0x46c87c5a0959f970)])]
private lemma uCPt:uA0p=uA0h.map (triMix (jet0.map (fun r=>shift r 1))):=by decide +kernel
private def uA0i:List V:=[[(elt 0x6651da700dfe5802),(elt 0xefeb6df08ba8bb2c),(elt 0x697dfb11fb0b80a6),(elt 0xbd1a6998963f2f2),(elt 0xb9afb04a015bea5d),(elt 0x802ae525e88ddcca),(elt 0xee28b8aa46c335f0)],[(elt 0x36dda9370d1cda66),(elt 0xfd739e6cc5cc0f49),(elt 0x92b824f478bce083),(elt 0x59e9f28fa2019b34),(elt 0x93e2794b7fe9482),(elt 0x6eff2cf4777efce7),(elt 0x3cf9a4a742e78f43)],[(elt 0xba703a6a04d5bcf3),(elt 0xf6e56476b7cd1a1d),(elt 0x79d02afefe7008c),(elt 0x84d586dfee767cec),(elt 0xde618eff387e2931),(elt 0x4ce5023e711def1c),(elt 0x6796adf9cc115be8)],[(elt 0xbcc6c9ae1b0db9ec),(elt 0x70826471b6eda2e9),(elt 0xf23081dfb636615e),(elt 0x366b577993cb956d),(elt 0x16f3444e83a920f0),(elt 0x71dfd04b813de73c),(elt 0x9c6542afa247c6b3)]]
private def uA0q:List Trip:=[([(elt 0x6651da700dfe5802),(elt 0xefeb6df08ba8bb2c),(elt 0x697dfb11fb0b80a6),(elt 0xbd1a6998963f2f2),(elt 0xb9afb04a015bea5d)],[(elt 0x802ae525e88ddcca),(elt 0xee28b8aa46c335f0),(elt 0xcb41eedac40e9eb0),(elt 0x3e4b3a00245300ba),(elt 0x442251b1e30042e3)],[(elt 0x1a520e44a504e457),(elt 0xba1093e658c29f4c),(elt 0xdb8d3adcb1e06d76),(elt 0x3a397f8a457108a0),(elt 0x7ed9afeeb58fa042)]),([(elt 0x36dda9370d1cda66),(elt 0xfd739e6cc5cc0f49),(elt 0x92b824f478bce083),(elt 0x59e9f28fa2019b34),(elt 0x93e2794b7fe9482)],[(elt 0x6eff2cf4777efce7),(elt 0x3cf9a4a742e78f43),(elt 0x6b73bf48f4d34b4e),(elt 0x83dec2a39198c9cc),(elt 0xa363b95b93919f61)],[(elt 0x1057604a12c6caab),(elt 0x1ffe84979ae8187b),(elt 0xa6941195fd1282bd),(elt 0x7b9abf3c42e544fb),(elt 0x7cd11b1f639b7c48)]),([(elt 0xba703a6a04d5bcf3),(elt 0xf6e56476b7cd1a1d),(elt 0x79d02afefe7008c),(elt 0x84d586dfee767cec),(elt 0xde618eff387e2931)],[(elt 0x4ce5023e711def1c),(elt 0x6796adf9cc115be8),(elt 0x5590645fa8904d95),(elt 0xa6bcc2880f689ea5),(elt 0x50d2af49d388effa)],[(elt 0xf23dc3cbf4ce48a0),(elt 0xac8e464a9362b060),(elt 0x8bf87c08a79f963),(elt 0xe066432bedb0902d),(elt 0xd3199e5a00d0649e)]),([(elt 0xbcc6c9ae1b0db9ec),(elt 0x70826471b6eda2e9),(elt 0xf23081dfb636615e),(elt 0x366b577993cb956d),(elt 0x16f3444e83a920f0)],[(elt 0x71dfd04b813de73c),(elt 0x9c6542afa247c6b3),(elt 0xb7d2a4da05cd9c9a),(elt 0x31dfc6a8951ce511),(elt 0x22dec55ef260b0e9)],[(elt 0xb4bba3dc1e208233),(elt 0x57b9d7524996e33a),(elt 0x993a70532b252ba5),(elt 0xacede6e12965e48f),(elt 0xf2ae38669e6b8ab4)])]
private lemma uCPu:uA0q=uA0i.map (triMix (jet0.map (fun r=>shift r 1))):=by decide +kernel
private def uA0j:List V:=[[(elt 0x79da861f05cdea10),(elt 0x95326e0516e066b8),(elt 0x501fe6a213d3b211),(elt 0xb85e95f73d945887),(elt 0x4f3786997b641c8b),(elt 0x30c761e877cfb147),(elt 0x23a37c7ab9715144)],[(elt 0x64fbf6d29d76ce7b),(elt 0xd815198c5003c4a8),(elt 0xe07eecbc96b5dfb0),(elt 0xd665c195a5ecf6e3),(elt 0x1fa29704142eb664),(elt 0x81317faffcd8d60d),(elt 0x294a18445d971bf5)],[(elt 0xa3eee157b3f990b9),(elt 0x95c583fcda3c5422),(elt 0x4ece423f215f619f),(elt 0x70ad6616db82d0ba),(elt 0xc4c69d2dda18ff6f),(elt 0x11010dc0865528ac),(elt 0xcf64cf15b2e75521)],[(elt 0x71cab67bcd8fc49f),(elt 0xb030ca84df00662e),(elt 0xfa02239f0687ac86),(elt 0x52e00b1a9e1e734a),(elt 0x96aeccf78b42da2),(elt 0x3b883628cc96a945),(elt 0x8393e8b21afdf8f5)]]
private def uA0r:List Trip:=[([(elt 0x79da861f05cdea10),(elt 0x95326e0516e066b8),(elt 0x501fe6a213d3b211),(elt 0xb85e95f73d945887),(elt 0x4f3786997b641c8b)],[(elt 0x30c761e877cfb147),(elt 0x23a37c7ab9715144),(elt 0x7c96e61b6410b989),(elt 0x5e6efc5b3787c440),(elt 0x2bb92ec8196fdd1b)],[(elt 0x33af3f2e0febf80e),(elt 0x3f9a2d08d39f6824),(elt 0x8ff38423ba9a1a3d),(elt 0x43b64281a074b48f),(elt 0xf4d241035faf77ed)]),([(elt 0x64fbf6d29d76ce7b),(elt 0xd815198c5003c4a8),(elt 0xe07eecbc96b5dfb0),(elt 0xd665c195a5ecf6e3),(elt 0x1fa29704142eb664)],[(elt 0x81317faffcd8d60d),(elt 0x294a18445d971bf5),(elt 0xef227eda60423b43),(elt 0xc56d867a8459853f),(elt 0x30962df42d923620)],[(elt 0x2037b0e7e76e3082),(elt 0xd1a71f5b4bf6d474),(elt 0x8137b18eef838171),(elt 0xa34deb8dae2a1685),(elt 0x8582325d31179db0)]),([(elt 0xa3eee157b3f990b9),(elt 0x95c583fcda3c5422),(elt 0x4ece423f215f619f),(elt 0x70ad6616db82d0ba),(elt 0xc4c69d2dda18ff6f)],[(elt 0x11010dc0865528ac),(elt 0xcf64cf15b2e75521),(elt 0xae4858ef71e8ad8b),(elt 0x26ad4f655d6492fe),(elt 0xc64bdfde5b420355)],[(elt 0xaffde22527cfdc20),(elt 0x5f7d463f9f3fa7ea),(elt 0xfbf08b7af19e887a),(elt 0x75213ecf70fff120),(elt 0x7f5790b1cbb70c9a)]),([(elt 0x71cab67bcd8fc49f),(elt 0xb030ca84df00662e),(elt 0xfa02239f0687ac86),(elt 0x52e00b1a9e1e734a),(elt 0x96aeccf78b42da2)],[(elt 0x3b883628cc96a945),(elt 0x8393e8b21afdf8f5),(elt 0x25fa3f33d0a11435),(elt 0x2e6da8989f47f501),(elt 0x6da390c1aed77b6f)],[(elt 0x7cacc1280d9abad),(elt 0x55cfbb130876052b),(elt 0x3bc76c5280f2f722),(elt 0x280f1ad729b643f9),(elt 79686620678352333)])]
private lemma uCPv:uA0r=uA0j.map (triMix (jet0.map (fun r=>shift r 1))):=by decide +kernel
private def uA0k:List V:=[[(elt 0x6e8ee6bcb7d389f9),(elt 0x213959a6dddca558),(elt 0xdf738954a2327281),(elt 0xb55e5889d6492e4e),(elt 0xeb2acddd88956a37),(elt 0x59f9f02a2d814569),(elt 0xa8c17eaff50da764)],[(elt 0xf5ab195aad39f40c),(elt 0x64156e54f9209347),(elt 0xcf66fea90d678921),(elt 0xe21d763d344c2012),(elt 0xc066ab77dec7a5d2),(elt 0xad6ceb633f3149fe),(elt 0xfdb5c660936cf174)],[(elt 0x90df2a487f424396),(elt 0xee9e2bd845a7b474),(elt 0x3af931f224a8251d),(elt 0xafe6864143c94818),(elt 0xe4b1df1a32947310),(elt 0xcfc75c64a556bb6d),(elt 0x9d1c0896b5c61b46)],[(elt 0x1cabf719f4d4c685),(elt 0xe2eb3a1f08393389),(elt 0xe333fdeb45d1151a),(elt 0x5eea04c71307c477),(elt 0xa55ee43b673c9932),(elt 0xfa966bf6f73491e1),(elt 0x6e2953f69b213d96)]]
private def uA0s:List Trip:=[([(elt 0x6e8ee6bcb7d389f9),(elt 0x213959a6dddca558),(elt 0xdf738954a2327281),(elt 0xb55e5889d6492e4e),(elt 0xeb2acddd88956a37)],[(elt 0x59f9f02a2d814569),(elt 0xa8c17eaff50da764),(elt 0xebd2d873616a5c2a),(elt 0x4c2d94fc3900dbc6),(elt 0x27b96d45934684ff)],[(elt 0xc9fe0aeb5b2a8786),(elt 0x14954ad355657cd7),(elt 0x2f8f32a71dbe4c51),(elt 0xa0eba8da53a54de3),(elt 0x179ef56093ac7987)]),([(elt 0xf5ab195aad39f40c),(elt 0x64156e54f9209347),(elt 0xcf66fea90d678921),(elt 0xe21d763d344c2012),(elt 0xc066ab77dec7a5d2)],[(elt 0xad6ceb633f3149fe),(elt 0xfdb5c660936cf174),(elt 0xf5a3f9e753cf74bc),(elt 0xde898808dea1b41c),(elt 0xcf8cdb6d876fa956)],[(elt 0xfe79a3cddfc23234),(elt 0x47d22c874eda0088),(elt 0x8ffe57c2511b6ad4),(elt 0xd09db6d1a9c55dcc),(elt 0x660bc56b66711659)]),([(elt 0x90df2a487f424396),(elt 0xee9e2bd845a7b474),(elt 0x3af931f224a8251d),(elt 0xafe6864143c94818),(elt 0xe4b1df1a32947310)],[(elt 0xcfc75c64a556bb6d),(elt 0x9d1c0896b5c61b46),(elt 0x81bd201573557467),(elt 0x10337d024dd2e8ec),(elt 0x95c4d26ae64e97a8)],[(elt 0x6b0a24b9e7634a73),(elt 0x593f343b9ebb131c),(elt 0x2bbf07fc4719543b),(elt 0xbc81b3fdfde255c0),(elt 0x97e535cde03c337f)]),([(elt 0x1cabf719f4d4c685),(elt 0xe2eb3a1f08393389),(elt 0xe333fdeb45d1151a),(elt 0x5eea04c71307c477),(elt 0xa55ee43b673c9932)],[(elt 0xfa966bf6f73491e1),(elt 0x6e2953f69b213d96),(elt 0xe0ee571f62143190),(elt 0xfd1540f31ba26f0c),(elt 0x4b2dc595e020021d)],[(elt 0x35e284d13e864433),(elt 0xd87847c88bf7dbb1),(elt 0xd19db92038a75913),(elt 0x5776cf32b932afe8),(elt 0x4d1baf9a3efacbbe)])]
private lemma uCPw:uA0s=uA0k.map (triMix (jet0.map (fun r=>shift r 1))):=by decide +kernel
private def uA0l:List V:=[[(elt 0x80a00b1a850b9497),(elt 0x31cc44356e7c98db),(elt 0x22ede108e7cc8374),(elt 0x5f2ca2ba5644ac31),(elt 0x2eb49b93f88c60e5),(elt 0xb73f0eac0227fdc8),(elt 0xc2dde56f2b404f45)],[(elt 0xad8fce10aca0b053),(elt 0x686a4a00846faa84),(elt 0x3f14616be6a69948),(elt 0x35e4feef0730e733),(elt 0x3f94eba065b5a45c),(elt 0xced2a77e5480c9bb),(elt 0x2508c654f309c838)],[(elt 0x29fd4bf6fd6443c9),(elt 0x74dc17fa6d84e14),(elt 0x19e5e04afcef9753),(elt 0x8be390170f0fa75f),(elt 0x55ca8df88cc684b9),(elt 0xe30df806daf44c2c),(elt 0xb5f4a5021ad22340)],[(elt 0x9fd39332b7a031b6),(elt 0xef96a135b556c21a),(elt 0xc790e4be8427f4e7),(elt 0xf7bedec88c195b98),(elt 0xa22514bad8d192c4),(elt 0xf05d23b29aa00487),(elt 0xde494af28ea09c64)]]
private def uA0t:List Trip:=[([(elt 0x80a00b1a850b9497),(elt 0x31cc44356e7c98db),(elt 0x22ede108e7cc8374),(elt 0x5f2ca2ba5644ac31),(elt 0x2eb49b93f88c60e5)],[(elt 0xb73f0eac0227fdc8),(elt 0xc2dde56f2b404f45),(elt 0xf82890c72997939b),(elt 0xd431fccc486c11a),(elt 0x8fb398e186123f55)],[(elt 0xcefb5e9f2fa1ecb1),(elt 0x441342b3101124f5),(elt 0x87814f456dcd8bd6),(elt 0x1275eec8ab672505),(elt 0xa9e2110fc4c28732)]),([(elt 0xad8fce10aca0b053),(elt 0x686a4a00846faa84),(elt 0x3f14616be6a69948),(elt 0x35e4feef0730e733),(elt 0x3f94eba065b5a45c)],[(elt 0xced2a77e5480c9bb),(elt 0x2508c654f309c838),(elt 0x46239203f083316),(elt 0x3ccd456fb6cf8472),(elt 0x415f282fea9452b4)],[(elt 0x293566e7bc9e5e8),(elt 0xc1381846d36527b5),(elt 0x48976bb6ff39a785),(elt 0xb34fe1743b5ad85),(elt 0x43e50a403b34910e)]),([(elt 0x29fd4bf6fd6443c9),(elt 0x74dc17fa6d84e14),(elt 0x19e5e04afcef9753),(elt 0x8be390170f0fa75f),(elt 0x55ca8df88cc684b9)],[(elt 0xe30df806daf44c2c),(elt 0xb5f4a5021ad22340),(elt 0x7b8f845e0e2c2e47),(elt 0x120103e11d346dd6),(elt 0xf8f77e5c49c96e21)],[(elt 0x9faa54112bd8e4cb),(elt 0x6aacba08c90da6d6),(elt 0xe5a9bb9be8c49f8e),(elt 0x529eb83eab98063b),(elt 0xe819ff681a3bac38)]),([(elt 0x9fd39332b7a031b6),(elt 0xef96a135b556c21a),(elt 0xc790e4be8427f4e7),(elt 0xf7bedec88c195b98),(elt 0xa22514bad8d192c4)],[(elt 0xf05d23b29aa00487),(elt 0xde494af28ea09c64),(elt 0x1a43666b4fde1f1d),(elt 0x1f05b84b0e8cb7fb),(elt 0x70369a25e0fcc8d6)],[(elt 0xba7d4495064a2be),(elt 0x5e3ea439c59a882f),(elt 0xa3a87c4e114032b8),(elt 0x2647f9e2fb26aec6),(elt 0x87da6a625b35ab22)])]
private lemma uCPx:uA0t=uA0l.map (triMix (jet0.map (fun r=>shift r 1))):=by decide +kernel
private def uA0m:List V:=[[(elt 0x9d90caeae45d2e3c),(elt 0x199e02b0bdb060c),(elt 0x1d6fa7c906df20d5),(elt 0x430871053be1f51),(elt 0xc7fa06fd5423726a),(elt 0x8e1cda8fc3f5fceb),(elt 0x16725b086b00f8b3)],[(elt 0x69a27cb1ede53a15),(elt 0xf313174dccba6495),(elt 0xfec17121246baf1d),(elt 0x6a2a6aea51abf9ab),(elt 0x3d424a0cd84ca6f0),(elt 0xacae9a297e2f3c11),(elt 0x6226c46b544062cc)],[(elt 0xde07539188ecee9f),(elt 0x702dda506a65f49a),(elt 0x44a558a85f8d3d3d),(elt 0xd077d9b347475253),(elt 0xf3b9d5f2348471df),(elt 0x4c46fc2b7f18f8f0),(elt 0x90c26f9d339a5e8)],[(elt 0xd99943639ed44999),(elt 0xe9789964db46ed),(elt 0x5c29244d749750e6),(elt 0x43dc547188a3e305),(elt 0x72327098734fbac4),(elt 0xa0e7cf3f36784814),(elt 0x49a15349554fb198)]]
private def uA0u:List Trip:=[([(elt 0x9d90caeae45d2e3c),(elt 0x199e02b0bdb060c),(elt 0x1d6fa7c906df20d5),(elt 0x430871053be1f51),(elt 0xc7fa06fd5423726a)],[(elt 0x8e1cda8fc3f5fceb),(elt 0x16725b086b00f8b3),(elt 0x425c7dd191195b56),(elt 0xf995d1a6efab409f),(elt 0x97377cd94f978363)],[(elt 0xa1d51148d4318a80),(elt 0x7991d1f0c1b9f43d),(elt 0x73351409073d80b4),(elt 0xcb4b0d31c1a6c896),(elt 0xa4b70cafa9387175)]),([(elt 0x69a27cb1ede53a15),(elt 0xf313174dccba6495),(elt 0xfec17121246baf1d),(elt 0x6a2a6aea51abf9ab),(elt 0x3d424a0cd84ca6f0)],[(elt 0xacae9a297e2f3c11),(elt 0x6226c46b544062cc),(elt 0x1d5b86dcfee0fa84),(elt 0xea10ef0f68bab056),(elt 0x9095d319b4cfda88)],[(elt 0xd1c253be13dcc8b5),(elt 0xc0d60014e6d43f93),(elt 0x683bdcfdc7456d2),(elt 0x5b3db9565c5d8f15),(elt 0x19321d392ad5b191)]),([(elt 0xde07539188ecee9f),(elt 0x702dda506a65f49a),(elt 0x44a558a85f8d3d3d),(elt 0xd077d9b347475253),(elt 0xf3b9d5f2348471df)],[(elt 0x4c46fc2b7f18f8f0),(elt 0x90c26f9d339a5e8),(elt 0xa63e9ae8ddb91f79),(elt 0xc925b320b3a17388),(elt 0x49e3a0b7bec40605)],[(elt 0xf8820c78b29aae94),(elt 0x26fd672e3a929272),(elt 0xaa005c10858aa1d9),(elt 0x59b919c4fd92029c),(elt 0xa79ae6c7e071707)]),([(elt 0xd99943639ed44999),(elt 0xe9789964db46ed),(elt 0x5c29244d749750e6),(elt 0x43dc547188a3e305),(elt 0x72327098734fbac4)],[(elt 0xa0e7cf3f36784814),(elt 0x49a15349554fb198),(elt 0x6bcb103d7ef77706),(elt 0x6e6d6932fbe3e3f),(elt 0x1eb7884c201b7a76)],[(elt 0x5ff53cda2ece43c6),(elt 0x67bacf1bdb8b0c74),(elt 0x60a2e2ec31c98bb2),(elt 0x643827dc2cb37133),(elt 0x26fd0ccc1df644c)])]
private lemma uCPy:uA0u=uA0m.map (triMix (jet0.map (fun r=>shift r 1))):=by decide +kernel
private def uA0n:List V:=[[(elt 0x9241eff66b1e9e40),(elt 0x130c478b18082698),(elt 0x2c201b2a27f12725),(elt 0x71bb8f1ef2ed565a),(elt 0xe9bbbfeac85c03c6),(elt 0xc2c68f7528c89eb4),(elt 0x1c3379e7ef155df7)],[(elt 0x87a3093a67f620c6),(elt 0x29d980bc81d3a8e8),(elt 0x9edf3e288c9d9ac4),(elt 0xce1e70a583d04868),(elt 0xccbf8ad63c7c3062),(elt 0xbbc3617cab601eef),(elt 0x514f8ede61f0614d)],[(elt 0x84f8ad0e880982e3),(elt 0xca5b859bcfa7687e),(elt 0xfc2d2630c521d5dd),(elt 0x499c4b773642dcff),(elt 0x47c56f32579230d2),(elt 0x4e2233b67b94d744),(elt 0xb3bbcd25c6016979)],[0,0,0,0,0,(elt 0x8e1adf64c0c45971),(elt 0xa0aae730c2ef3b37)]]
private def uA0v:List Trip:=[([(elt 0x9241eff66b1e9e40),(elt 0x130c478b18082698),(elt 0x2c201b2a27f12725),(elt 0x71bb8f1ef2ed565a),(elt 0xe9bbbfeac85c03c6)],[(elt 0xc2c68f7528c89eb4),(elt 0x1c3379e7ef155df7),(elt 0x9a60259cf7ac9526),(elt 0xdc3513ffaf78a905),(elt 0xf0625607d562f4cd)],[(elt 0x40d73490d74f67f3),(elt 0x754cd60a9abcda1),(elt 0x71177128a3a4b6b7),(elt 0x46c1c856092310b8),(elt 0xe4546f18c87639f7)]),([(elt 0x87a3093a67f620c6),(elt 0x29d980bc81d3a8e8),(elt 0x9edf3e288c9d9ac4),(elt 0xce1e70a583d04868),(elt 0xccbf8ad63c7c3062)],[(elt 0xbbc3617cab601eef),(elt 0x514f8ede61f0614d),(elt 0xa94bc9d7cf9e8064),(elt 0x21231020efcd34b0),(elt 0x2f7ecf0748306e28)],[(elt 0xeadc5dfb12296b92),(elt 0xbf92196fde30d610),(elt 0x63642a41861f94c4),(elt 0xf66e4887c3ab4189),(elt 0xacc98acd5dc7fb4d)]),([(elt 0x84f8ad0e880982e3),(elt 0xca5b859bcfa7687e),(elt 0xfc2d2630c521d5dd),(elt 0x499c4b773642dcff),(elt 0x47c56f32579230d2)],[(elt 0x4e2233b67b94d744),(elt 0xb3bbcd25c6016979),(elt 0xf2d8097e1ead895f),(elt 0x7dcb36451fc4db4),(elt 0x7d5b6af526368675)],[(elt 0xfe9c30007c6b74db),(elt 0xd12e111df38775e7),(elt 0xb4a3039aae12acec),(elt 0x13cd66bc0a9ea964),(elt 0x94d5da7ee4792b4)]),([0,0,0,0,0],[(elt 0x8e1adf64c0c45971),(elt 0xa0aae730c2ef3b37),(elt 0x5bc9754ea9440cc3),(elt 0x1ca7c1f9f903d5ff),(elt 0x170c67c9481a9b6)],[(elt 0xd6aab2bd618b965b),(elt 0xe39a0f0ba0248ad7),(elt 0xad0ddcef2365bdbe),(elt 0x662e11cae8eb68a8),(elt 0x327b56bd1d061dc2)])]
private lemma uCPz:uA0v=uA0n.map (triMix (jet0.map (fun r=>shift r 1))):=by decide +kernel
private def uA0w:List V:=uA0g++uA0h++uA0i++uA0j++uA0k++uA0l++uA0m++uA0n
private def jet0x1:List Trip:=uA0o++uA0p++uA0q++uA0r++uA0s++uA0t++uA0u++uA0v
private lemma uCPr:jet0x1=uA0w.map (triMix (jet0.map (fun r=>shift r 1))):=by simp only[jet0x1,uA0w,List.map_append,uCPs,uCPt,uCPu,uCPv,uCPw,uCPx,uCPy,uCPz]
private def uA0x:List V:=[[(elt 0x7050008a05553592),(elt 0xaf3bde3809312726),(elt 0x9b44dc4f06aed72f),(elt 0xe5b686346b36a778),(elt 0x1948af5c985924b5),(elt 0xc607f1100a6249c),(elt 0x6e1dd6ead9bbf5cb)],[(elt 0x456d310e8d93dcfb),(elt 0xbbecbce72c1ab6e7),(elt 0xcc924e60d8958195),(elt 0xfd16d3c814411941),(elt 0xfbffe69d4e95dbac),(elt 0xb78523e08cd46917),(elt 0x8690494f8b4c8abe)],[(elt 0x639fef5d57cc50f8),(elt 0xc0d7ea7d3ad7e58c),(elt 0x20b923e65d42cf06),(elt 0xd452c213ac9d176c),(elt 0x70dbe01d84873265),(elt 0x27c9a7108922eea2),(elt 0xa8921ecac9eb7498)],[(elt 0xfab464cac973c40d),(elt 0xa3a811378207afd4),(elt 0xaf093d104f5db8a),(elt 0x9aa81702d651ffa9),(elt 0x995fb6b64a10aa28),(elt 0xf0c20e79a1f7b89a),(elt 0xa0cd0d754c4fff47)]]
private def uA05:List Trip:=[([(elt 0x7050008a05553592),(elt 0xaf3bde3809312726),(elt 0x9b44dc4f06aed72f),(elt 0xe5b686346b36a778),(elt 0x1948af5c985924b5)],[(elt 0xc607f1100a6249c),(elt 0x6e1dd6ead9bbf5cb),(elt 0x249f3f4ead52049d),(elt 0x414a55c3e3f84bac),(elt 0x97bd77d275979b9d)],[(elt 0xcbd3f77a0473dfd5),(elt 0xfaa8dd5fa4d576b0),(elt 0xabd17f30663638ce),(elt 0x8a6d723592d2563f),(elt 0x3aff3967c659849f)]),([(elt 0x456d310e8d93dcfb),(elt 0xbbecbce72c1ab6e7),(elt 0xcc924e60d8958195),(elt 0xfd16d3c814411941),(elt 0xfbffe69d4e95dbac)],[(elt 0xb78523e08cd46917),(elt 0x8690494f8b4c8abe),(elt 0x7c62156c57f477c),(elt 0x87ed51b3fd789cc2),(elt 0xc5c300e0db2f0929)],[(elt 0x70e6831bf7a2175f),(elt 0xf8b55910778418ee),(elt 0x5e3d9a0425787b4b),(elt 0xa675b3716a55a4d3),(elt 0xb180c6483aee5757)]),([(elt 0x639fef5d57cc50f8),(elt 0xc0d7ea7d3ad7e58c),(elt 0x20b923e65d42cf06),(elt 0xd452c213ac9d176c),(elt 0x70dbe01d84873265)],[(elt 0x27c9a7108922eea2),(elt 0xa8921ecac9eb7498),(elt 0x3626c52a54edcaf1),(elt 0x33342d09c007138a),(elt 0x9144c10018b81d)],[(elt 0x6687548eee5433f8),(elt 0xbbe18cd551e0c9d6),(elt 0x634a7f8da0580fa7),(elt 0x6bdbc2527bc057e0),(elt 0x9f7e213cf0253b0e)]),([(elt 0xfab464cac973c40d),(elt 0xa3a811378207afd4),(elt 0xaf093d104f5db8a),(elt 0x9aa81702d651ffa9),(elt 0x995fb6b64a10aa28)],[(elt 0xf0c20e79a1f7b89a),(elt 0xa0cd0d754c4fff47),(elt 0xdb9a1614d19014d1),(elt 0xf768ba7277d5b7b9),(elt 0x5fcd64cac5f3d96b)],[(elt 0x66509776d8248e97),(elt 0x6b7df0f7975a5f59),(elt 0x3c54dc43a1e33989),(elt 0xcb4d3a10d37181c0),(elt 0xa91efa748f50157d)])]
private lemma uCP1:uA05=uA0x.map (triMix (jet0.map (fun r=>shift r 2))):=by decide +kernel
private def uA0y:List V:=[[(elt 0x30145bc7392e7757),(elt 0xe3eae0dc2bd291e3),(elt 0x9b4c0ddc206f4f69),(elt 0x70d4362b0ffb49d7),(elt 0xc112bd2dd6b666a7),(elt 0xc7acffd8df3b54ba),(elt 0xd56cca25326dd74f)],[(elt 0xb8935d38aca46a42),(elt 0xf904a96cea04a785),(elt 0xc5a752395796265f),(elt 0xa5152a71fd4487e6),(elt 0xc78161b348d7c7d6),(elt 0x44273a39942d6c7a),(elt 0x92da466ed8f0161f)],[(elt 0x59f4f014a6eeca84),(elt 0x736a1bcf1cf1c2b7),(elt 0x1ec8c195d19004a6),(elt 0x6daa483006c9ce13),(elt 0x577d12394f4ca66c),(elt 0x65fb144fbf2e4036),(elt 0x22f35a13fa755d93)],[(elt 0xa248fb87de0af73c),(elt 0x4bad3ad5e8d905cb),(elt 0x10084dee82f72b03),(elt 0x2a0313dcfd81b217),(elt 0xee53866db13a7b5e),(elt 0x6146f1eb653e2c6d),(elt 0xe835bf3d09b47e17)]]
private def uA06:List Trip:=[([(elt 0x30145bc7392e7757),(elt 0xe3eae0dc2bd291e3),(elt 0x9b4c0ddc206f4f69),(elt 0x70d4362b0ffb49d7),(elt 0xc112bd2dd6b666a7)],[(elt 0xc7acffd8df3b54ba),(elt 0xd56cca25326dd74f),(elt 0x341f493d17ab13c9),(elt 0x1857cac4f22f4d16),(elt 0xb241d64829386444)],[(elt 0xfb9145367a3729ed),(elt 0x3a7b5da621f8ce7d),(elt 0x2ffec72e6553c536),(elt 0x941b2e61a36b1cb1),(elt 0x1d7b6186c4596f61)]),([(elt 0xb8935d38aca46a42),(elt 0xf904a96cea04a785),(elt 0xc5a752395796265f),(elt 0xa5152a71fd4487e6),(elt 0xc78161b348d7c7d6)],[(elt 0x44273a39942d6c7a),(elt 0x92da466ed8f0161f),(elt 0xe7d0e4d4605a2eb9),(elt 0xf8ab241c5b624237),(elt 0xb482bcde8b352eac)],[(elt 0x8f6c2e825bbadbad),(elt 0x93102db82c379fa0),(elt 0x811c252fb5a94725),(elt 0xc520f96cf04ab79),(elt 0x6afd6469b58b465e)]),([(elt 0x59f4f014a6eeca84),(elt 0x736a1bcf1cf1c2b7),(elt 0x1ec8c195d19004a6),(elt 0x6daa483006c9ce13),(elt 0x577d12394f4ca66c)],[(elt 0x65fb144fbf2e4036),(elt 0x22f35a13fa755d93),(elt 0x7e5d747963108a08),(elt 0x79c1f7c8920dfcf),(elt 0xec42afd1ae12961a)],[(elt 0x4acb445a24188b33),(elt 0x1830fbbcc00567c3),(elt 0xa3146066fe793104),(elt 0x1286e8b546f8c684),(elt 0x165d3f3016854de7)]),([(elt 0xa248fb87de0af73c),(elt 0x4bad3ad5e8d905cb),(elt 0x10084dee82f72b03),(elt 0x2a0313dcfd81b217),(elt 0xee53866db13a7b5e)],[(elt 0x6146f1eb653e2c6d),(elt 0xe835bf3d09b47e17),(elt 0xd098097ee4042d2a),(elt 0xac0de5f50165dc99),(elt 0x10409b54ee6f1a22)],[(elt 0x81bc17fe3b8fbe6c),(elt 0xcdece9e0e9ec542d),(elt 0xa8bc4c093aa46c6b),(elt 0x1ae4f86e453617d8),(elt 0x34533fc1312d2aa4)])]
private lemma uCP2:uA06=uA0y.map (triMix (jet0.map (fun r=>shift r 2))):=by decide +kernel
private def uA0z:List V:=[[(elt 0x7a7a8b4126d793ef),(elt 0xe6ed106c2476c32f),(elt 0x8c142c226515c0d4),(elt 0x5ab5ffb9ec98a403),(elt 0x7b0c894686d962a4),(elt 0xce7f047e4f279cc4),(elt 0x2fa3ae2909a794bd)],[(elt 0x30efc5ec2991e459),(elt 0xca8ceb4dd96748c0),(elt 0x8fea64743d56f889),(elt 0x93a9eb21b6ca3b58),(elt 0x5f7d68bd3b0b639c),(elt 0x972d349fb8c99c46),(elt 0x43e672bb611d8d6a)],[(elt 0x4b63a3b3c59bb64f),(elt 0x3ebdbbe3f1a04b39),(elt 0xf9dc91b695fb27a4),(elt 0xfc767915e37880a9),(elt 0xb93ae79a0f10ec36),(elt 0xe7fb656241a92669),(elt 0x88c7eb098b14721a)],[(elt 0x98df8e3f96c52960),(elt 0x764f3bdb9a28b915),(elt 0x9f1b66410f1aaeee),(elt 0x397d861dbaec94d7),(elt 0x283bfc07d1ef18b5),(elt 0xfd49c88ed43e0f45),(elt 0x9ebd09d030245a49)]]
private def uA07:List Trip:=[([(elt 0x7a7a8b4126d793ef),(elt 0xe6ed106c2476c32f),(elt 0x8c142c226515c0d4),(elt 0x5ab5ffb9ec98a403),(elt 0x7b0c894686d962a4)],[(elt 0xce7f047e4f279cc4),(elt 0x2fa3ae2909a794bd),(elt 0xb7c66353c2b0d8da),(elt 0x590a385fc1569c91),(elt 0xbb2165df39d04d6d)],[(elt 0x21e9ed3f8290e079),(elt 0x7c2b0028d348d79b),(elt 0x58d14eb9c8296c19),(elt 0x68d3b6ae68d76b52),(elt 0xd5ba32812e2d400)]),([(elt 0x30efc5ec2991e459),(elt 0xca8ceb4dd96748c0),(elt 0x8fea64743d56f889),(elt 0x93a9eb21b6ca3b58),(elt 0x5f7d68bd3b0b639c)],[(elt 0x972d349fb8c99c46),(elt 0x43e672bb611d8d6a),(elt 0x89fdaf6a2ce98004),(elt 0x4ea02583964eac6c),(elt 0x54cdd6eabcf7e67d)],[(elt 0x12c82d48e947be09),(elt 0xbbf0debf702ee432),(elt 0xf19e638d00514685),(elt 0xe065782c802c3207),(elt 0x1873da30c0bed0f4)]),([(elt 0x4b63a3b3c59bb64f),(elt 0x3ebdbbe3f1a04b39),(elt 0xf9dc91b695fb27a4),(elt 0xfc767915e37880a9),(elt 0xb93ae79a0f10ec36)],[(elt 0xe7fb656241a92669),(elt 0x88c7eb098b14721a),(elt 0x39aef0a17ef0e509),(elt 0x582f31826826fc76),(elt 0x4ac2d83474aa15ca)],[(elt 0xb1105c86a076fd08),(elt 0x336e9b7b24d31456),(elt 0x8f5d7481224c2e4d),(elt 0xe721106ed1409c),(elt 0x88c0bef18d6e69ad)]),([(elt 0x98df8e3f96c52960),(elt 0x764f3bdb9a28b915),(elt 0x9f1b66410f1aaeee),(elt 0x397d861dbaec94d7),(elt 0x283bfc07d1ef18b5)],[(elt 0xfd49c88ed43e0f45),(elt 0x9ebd09d030245a49),(elt 0xfe88830f21cee5df),(elt 0x360ea1240de80057),(elt 0xce39ef2a4b04874d)],[(elt 0xb19b4cc27a1b067f),(elt 0xa35d11b06be87bda),(elt 0xd11178361e404e48),(elt 0x2d51b30f1ae00433),(elt 0x4c82fa491343a9df)])]
private lemma uCP3:uA07=uA0z.map (triMix (jet0.map (fun r=>shift r 2))):=by decide +kernel
private def uA00:List V:=[[(elt 0x9f6e09dcfd4c5bdc),(elt 0xb4258acaaa533a83),(elt 0x7d21478963513fca),(elt 0x36e3994e392398e3),(elt 0x72d8a8d9710529ed),(elt 0xf565f026912c4d45),(elt 0x70ca685f0d703cf7)],[(elt 0x624246371a7ccdf5),(elt 0x7ac60d62be0b36cd),(elt 0x21fd47c2554ba2e9),(elt 0x70a9b6088c8370d9),(elt 0x6ff2554295762d7f),(elt 0x46bd044cdbad9941),(elt 0x8e3793c77679c5e8)],[(elt 0x8ce74a5748ded781),(elt 0x8e81acfbfa9fb8a2),(elt 0x2f158007503ed352),(elt 0x2dc0eb424c2a3a13),(elt 0xdfb759f211f7192a),(elt 0xf66131adaf238fbd),(elt 0x68d80db33a02b6c6)],[(elt 0x7be061fe1e8d35c6),(elt 0xaf932798f12cc9a8),(elt 0x3542c83cb7268e76),(elt 0xa382840cca366a40),(elt 0xe6e8d43ff8303594),(elt 0x840a7a8399338faf),(elt 0x1a8dc68e64f0a6ff)]]
private def uA08:List Trip:=[([(elt 0x9f6e09dcfd4c5bdc),(elt 0xb4258acaaa533a83),(elt 0x7d21478963513fca),(elt 0x36e3994e392398e3),(elt 0x72d8a8d9710529ed)],[(elt 0xf565f026912c4d45),(elt 0x70ca685f0d703cf7),(elt 0x5cc52758935dab8b),(elt 0x34e59162d74f0ee7),(elt 0xa42f3e745a97dcea)],[(elt 0xbace05dbb0589b66),(elt 0x9fbd8d0d4e5d8d7f),(elt 0xf0255787618ecb73),(elt 0x4a6eb3c264d4d9bb),(elt 0xca0bb410e88cd38)]),([(elt 0x624246371a7ccdf5),(elt 0x7ac60d62be0b36cd),(elt 0x21fd47c2554ba2e9),(elt 0x70a9b6088c8370d9),(elt 0x6ff2554295762d7f)],[(elt 0x46bd044cdbad9941),(elt 0x8e3793c77679c5e8),(elt 0x7590fcb8e32e742b),(elt 0x1f5771015bed3456),(elt 0xa5bd81fbfd8f391b)],[(elt 0x23c4bde66e1bd57d),(elt 0x99c28733946d158a),(elt 0x51436656f12d522f),(elt 0x9060a6ab077b8b43),(elt 0x181842e91ec349d8)]),([(elt 0x8ce74a5748ded781),(elt 0x8e81acfbfa9fb8a2),(elt 0x2f158007503ed352),(elt 0x2dc0eb424c2a3a13),(elt 0xdfb759f211f7192a)],[(elt 0xf66131adaf238fbd),(elt 0x68d80db33a02b6c6),(elt 0x76b69466325a7214),(elt 0x634e9d5c4e70b017),(elt 0x8c3ab23e9e5200eb)],[(elt 0xdd166bbee91ecd5a),(elt 0xcb36779caf2dd59c),(elt 0xcad612226887859c),(elt 0x7bc7859badb61a90),(elt 0x428759cdce79dd4)]),([(elt 0x7be061fe1e8d35c6),(elt 0xaf932798f12cc9a8),(elt 0x3542c83cb7268e76),(elt 0xa382840cca366a40),(elt 0xe6e8d43ff8303594)],[(elt 0x840a7a8399338faf),(elt 0x1a8dc68e64f0a6ff),(elt 0x7cf8281e39f44947),(elt 0x3ef070f82fd8d97e),(elt 0xec83c6419dd5b296)],[(elt 0x803a1caeef9ede2e),(elt 0x4f63067711d2c271),(elt 0x1d2ad27e216014ed),(elt 0xca10fdcddc3d0bdc),(elt 0x1f29264904334460)])]
private lemma uCP4:uA08=uA00.map (triMix (jet0.map (fun r=>shift r 2))):=by decide +kernel
private def uA01:List V:=[[(elt 0x4e65c55e46a463c),(elt 0xbace8b7c6b73acb3),(elt 0x7a3ad4c1c7d342e2),(elt 0x1a8a10c9ef2c556f),(elt 0x24b6e1a9af7b7a3d),(elt 0x38bff2093f578532),(elt 0x119e744f4a7ae8c0)],[(elt 0xc57afb0a8a634a89),(elt 0xc532095c289670b4),(elt 0xc7f48c7de1afbc0b),(elt 0xe50c25baed44330c),(elt 0x6fcde24d8222eba9),(elt 0xf7b9c7372c69d225),(elt 0x825aa260db6837eb)],[(elt 0x1e3880bbde74c5af),(elt 0x68e99b4151b3b8c6),(elt 0x62031fd7d9019805),(elt 0x16fecf107ad3cc01),(elt 0x5e006c57779d6fd1),(elt 0xac1d37c70acf0cd5),(elt 0x8e8e339d8a65f4d2)],[(elt 0xa87e43e8c21e03e3),(elt 0xa5be949a000bba96),(elt 0x80eb07f8bca504bb),(elt 0xc94ce59fa788fd37),(elt 0x859eed0c2264829d),(elt 0x9293e311120e964a),(elt 0xd787fc7e3ee985c1)]]
private def uA09:List Trip:=[([(elt 0x4e65c55e46a463c),(elt 0xbace8b7c6b73acb3),(elt 0x7a3ad4c1c7d342e2),(elt 0x1a8a10c9ef2c556f),(elt 0x24b6e1a9af7b7a3d)],[(elt 0x38bff2093f578532),(elt 0x119e744f4a7ae8c0),(elt 0x10dd3290ad9bc242),(elt 0xda8279d410129fc0),(elt 0x6d2ac2b2f9ac98e7)],[(elt 0xfe6c56fbe45f810d),(elt 0x533a4c7f39c7a041),(elt 0x33443becb34fcec6),(elt 0xbcf00c2df7a064be),(elt 0x2823d741a73751cf)]),([(elt 0xc57afb0a8a634a89),(elt 0xc532095c289670b4),(elt 0xc7f48c7de1afbc0b),(elt 0xe50c25baed44330c),(elt 0x6fcde24d8222eba9)],[(elt 0xf7b9c7372c69d225),(elt 0x825aa260db6837eb),(elt 0xe8e7c1097b531db2),(elt 0x8a9aaea1809dea7a),(elt 0xbac8e60e19125830)],[(elt 0x23901f24533fcb15),(elt 0xe99651c6e93e421),(elt 0xd35e727e0f0f21b1),(elt 0x22738951922c3112),(elt 0x825645c7279c9d65)]),([(elt 0x1e3880bbde74c5af),(elt 0x68e99b4151b3b8c6),(elt 0x62031fd7d9019805),(elt 0x16fecf107ad3cc01),(elt 0x5e006c57779d6fd1)],[(elt 0xac1d37c70acf0cd5),(elt 0x8e8e339d8a65f4d2),(elt 0x670836ffa70fd51b),(elt 0x39ff1c31a3b170d0),(elt 0x5b3c2b63307202ff)],[(elt 0x36c284d24ade095c),(elt 0x48d5d04b52f05afc),(elt 0x1c53c59b02ff459f),(elt 0x4d6cfced57f14a25),(elt 0x7dfc54826312aed4)]),([(elt 0xa87e43e8c21e03e3),(elt 0xa5be949a000bba96),(elt 0x80eb07f8bca504bb),(elt 0xc94ce59fa788fd37),(elt 0x859eed0c2264829d)],[(elt 0x9293e311120e964a),(elt 0xd787fc7e3ee985c1),(elt 0xd11ae9c80b40cd81),(elt 0x1a4b14db0832177e),(elt 0x66f5502aeae89e77)],[(elt 0xd80ddc9a88a89c1),(elt 0xd3729fbbccd320ae),(elt 0xc482703176263d26),(elt 0x97a425cdabb2b613),(elt 0x18b23b0ca4696c41)])]
private lemma uCP5:uA09=uA01.map (triMix (jet0.map (fun r=>shift r 2))):=by decide +kernel
private def uA02:List V:=[[(elt 0x6f881346a09bf8b8),(elt 0x92c93982e58c79ff),(elt 0x8d962301d7909483),(elt 0x58752cba4d8a2e8f),(elt 0x8e84f5e11052e675),(elt 0xa4ad8e52e5e58280),(elt 0x79011d386fb9a8bc)],[(elt 0xf20d87bbacb00157),(elt 0x3b0e13ecbd9b53e3),(elt 0xf28fa79677f71135),(elt 0x96c93eab668a6cb8),(elt 0x195806fa68599c73),(elt 0x35bc4a7e4ea2ceab),(elt 0x4244ee1a5c4a850a)],[(elt 0x5717eed3cc59c03),(elt 0xb5f7cb1043a02451),(elt 0x33f9234caf79217f),(elt 0xd4589282bf09fdf1),(elt 0xcfa99f705142aa14),(elt 0xd054cdd2242691e6),(elt 0x3d76d7b4a5387c23)],[(elt 0xf8828512768ecaeb),(elt 0x29b4f5cd5cc6fd11),(elt 0x345db3eefcad201b),(elt 0x637ad00c29fc1116),(elt 0xaaca19e340a5e154),(elt 0x3293ceb59861cf80),(elt 0x47f63b1aa98752a6)]]
private def uA1A:List Trip:=[([(elt 0x6f881346a09bf8b8),(elt 0x92c93982e58c79ff),(elt 0x8d962301d7909483),(elt 0x58752cba4d8a2e8f),(elt 0x8e84f5e11052e675)],[(elt 0xa4ad8e52e5e58280),(elt 0x79011d386fb9a8bc),(elt 0xc530f57b9b1a5d98),(elt 0xca085a21a784b636),(elt 0xd2579ec2f3378ebb)],[(elt 0x77a8a6e6ea39d116),(elt 0xf4a50974c89d7951),(elt 0xa20be26bddf7ad3d),(elt 0x9415f66d280fbf8e),(elt 0xcf506c0cc693e88f)]),([(elt 0xf20d87bbacb00157),(elt 0x3b0e13ecbd9b53e3),(elt 0xf28fa79677f71135),(elt 0x96c93eab668a6cb8),(elt 0x195806fa68599c73)],[(elt 0x35bc4a7e4ea2ceab),(elt 0x4244ee1a5c4a850a),(elt 0x6ca4117e47532882),(elt 0x51d7f2e5b60918d4),(elt 0x336650bf303c119)],[(elt 0x94362f2008b13288),(elt 0xf98d09e7fd394a2d),(elt 0xb21eb76f8e063be7),(elt 0xa8bdf812321b4dfa),(elt 0xb906fcb88600daf3)]),([(elt 0x5717eed3cc59c03),(elt 0xb5f7cb1043a02451),(elt 0x33f9234caf79217f),(elt 0xd4589282bf09fdf1),(elt 0xcfa99f705142aa14)],[(elt 0xd054cdd2242691e6),(elt 0x3d76d7b4a5387c23),(elt 0x6ee9d16e1858fe6c),(elt 0xaa14b9df5a0b8e91),(elt 0xa3016e127572b22c)],[(elt 0x4cf8cb39c9f11779),(elt 0xaf8100bcd39dea00),(elt 0x6c98f67ff39d1d45),(elt 0x9cbaa2fdca439403),(elt 0x37ae5b49a2969c4e)]),([(elt 0xf8828512768ecaeb),(elt 0x29b4f5cd5cc6fd11),(elt 0x345db3eefcad201b),(elt 0x637ad00c29fc1116),(elt 0xaaca19e340a5e154)],[(elt 0x3293ceb59861cf80),(elt 0x47f63b1aa98752a6),(elt 0x48287bc3a435ba98),(elt 0xf374d02efa7ed2d4),(elt 0x9e3327427f1c54fc)],[(elt 0x50128c91ceb92cca),(elt 0x13f65a9fb3cb0371),(elt 0x8378b2c2c52869a4),(elt 0x9321b2268a31cfb8),(elt 0x7a6a4f2e2b5f8e)])]
private lemma uCP6:uA1A=uA02.map (triMix (jet0.map (fun r=>shift r 2))):=by decide +kernel
private def uA03:List V:=[[(elt 0x21e808db07595da2),(elt 0xdfe1dc1b9ffc79c5),(elt 0x89154f64ff765315),(elt 0xecf5996bfc2d6fb9),(elt 0x4c56a1b6d76bd9f7),(elt 0x7b0e08cf5a42a485),(elt 0x315429ee58ef1bc6)],[(elt 0xd8c5326c57c14079),(elt 0x960456d36a3e782),(elt 0x4c502f7a03ad01c6),(elt 0xad258c4487d6e1d9),(elt 0xca94acc1e98c76ee),(elt 0xed11371e2607186b),(elt 0xaf58eb282d1b2ad6)],[(elt 0xa04f69698ffe5999),(elt 0xec6ff586bcb864b5),(elt 0x1c91359ea983f945),(elt 0x54ba8df9ed5a6b4d),(elt 0x6050301307730c95),(elt 0x9c4537ffc32adbd9),(elt 0x507d2fbb1209ea4f)],[(elt 0x3799139ae6103360),(elt 0x24f140adcd9c2008),(elt 0xa2dcb9c084f22279),(elt 0xaf0c87e6b10ef57a),(elt 0xecb754e139223e30),(elt 0x241f005c4d17f31f),(elt 0x14a7211764150e82)]]
private def uA1B:List Trip:=[([(elt 0x21e808db07595da2),(elt 0xdfe1dc1b9ffc79c5),(elt 0x89154f64ff765315),(elt 0xecf5996bfc2d6fb9),(elt 0x4c56a1b6d76bd9f7)],[(elt 0x7b0e08cf5a42a485),(elt 0x315429ee58ef1bc6),(elt 0xe734529ba946f7a0),(elt 0x76420ab3d15eca0a),(elt 0xb3fe3831baee149b)],[(elt 0xcb1527ec093173a1),(elt 0x2594645f8992e4c0),(elt 0xd7f342cb9dba8f9),(elt 0xe25d4c9a484c00b8),(elt 0xaa399f79abca007f)]),([(elt 0xd8c5326c57c14079),(elt 0x960456d36a3e782),(elt 0x4c502f7a03ad01c6),(elt 0xad258c4487d6e1d9),(elt 0xca94acc1e98c76ee)],[(elt 0xed11371e2607186b),(elt 0xaf58eb282d1b2ad6),(elt 0x638b99a8772a9d64),(elt 0x43d14c2a10c7dc2f),(elt 0x869202b6155ef291)],[(elt 0xa9ef46c06d0c0f5f),(elt 0x4ded5b75646055c8),(elt 0x97504a26c479da9d),(elt 0xd65f852a41dcc8ad),(elt 0x5ce8e9523702be79)]),([(elt 0xa04f69698ffe5999),(elt 0xec6ff586bcb864b5),(elt 0x1c91359ea983f945),(elt 0x54ba8df9ed5a6b4d),(elt 0x6050301307730c95)],[(elt 0x9c4537ffc32adbd9),(elt 0x507d2fbb1209ea4f),(elt 0x22a97e0d2e34369f),(elt 0x8e0d059ba607ffe1),(elt 0xaf4a45e6095281e6)],[(elt 0x195ab702179a753a),(elt 0x676430b3bd795325),(elt 0x660996d65978168a),(elt 0x937d80933221cc94),(elt 0xbe973e6de3ee2f37)]),([(elt 0x3799139ae6103360),(elt 0x24f140adcd9c2008),(elt 0xa2dcb9c084f22279),(elt 0xaf0c87e6b10ef57a),(elt 0xecb754e139223e30)],[(elt 0x241f005c4d17f31f),(elt 0x14a7211764150e82),(elt 0x174e526a344b6fb),(elt 0x9376efb940ac84d4),(elt 0x6fa909b3e2c0ee34)],[(elt 0xf7b6f96b094c6697),(elt 0x3d9f9da6f019fbb0),(elt 0xdade82dbb2b09045),(elt 0x1d2badf71ad99f4a),(elt 0xb3d9aacead825158)])]
private lemma uCP7:uA1B=uA03.map (triMix (jet0.map (fun r=>shift r 2))):=by decide +kernel
private def uA04:List V:=[[(elt 0xc5c20bfbeaeca141),(elt 0x9e6992a5e497619a),(elt 0x18bae16f083ce022),(elt 0xb88cc71ba5779dfb),(elt 0x9478de81c48f81ef),(elt 0x94f644e6fa14f7f0),(elt 0xc4aebcc3640d0b51)],[(elt 0xfc937cedda221508),(elt 0x5a88ff78e7e27b14),(elt 0xf4afa03aff8041ec),(elt 0xdaffc9397fbca99d),(elt 0xe5590549047e6a18),(elt 0x7b13e484c9c59487),(elt 0xf2141c8fb399a1c8)],[(elt 0xb2c288bbca56978),(elt 0xc4bc024df26cf4c8),(elt 0x339db2a496aa07e2),(elt 0xa0624be7b9b56aba),(elt 0x90d9b002ed51970),(elt 0x377338244b5d5adc),(elt 0x850245ceccba1ab9)],[(elt 0x23f241dae9fef26d),(elt 0xfd2fdd8cddcc40c7),(elt 0x6b129d144d58004d),(elt 0x5ac941074e7d86e2),(elt 0x4a98a35cc6a68d3f),(elt 0xe53e2a901433d790),(elt 0x80c31c83cb39382a)]]
private def uA1C:List Trip:=[([(elt 0xc5c20bfbeaeca141),(elt 0x9e6992a5e497619a),(elt 0x18bae16f083ce022),(elt 0xb88cc71ba5779dfb),(elt 0x9478de81c48f81ef)],[(elt 0x94f644e6fa14f7f0),(elt 0xc4aebcc3640d0b51),(elt 0x9b8c3288bbf4dd75),(elt 0x6a519cc442d5df9f),(elt 0xa97949eeb7d1f53e)],[(elt 0xee2890472603cc9f),(elt 0xf2535d64d721dc57),(elt 0x63de6d7e2d786a89),(elt 0xc21e5805b7923659),(elt 0xdf3c8e1b60c8ced4)]),([(elt 0xfc937cedda221508),(elt 0x5a88ff78e7e27b14),(elt 0xf4afa03aff8041ec),(elt 0xdaffc9397fbca99d),(elt 0xe5590549047e6a18)],[(elt 0x7b13e484c9c59487),(elt 0xf2141c8fb399a1c8),(elt 0xcfaba9842a1d7c3f),(elt 0x23fc774682b5a901),(elt 0x8d24e71c50dd5a11)],[(elt 0x1a666857e0061834),(elt 0xea5d140e0cf9ce0a),(elt 0x86fc41770046621e),(elt 0x705000d542aeb),(elt 0xa04b410e644b6511)]),([(elt 0xb2c288bbca56978),(elt 0xc4bc024df26cf4c8),(elt 0x339db2a496aa07e2),(elt 0xa0624be7b9b56aba),(elt 0x90d9b002ed51970)],[(elt 0x377338244b5d5adc),(elt 0x850245ceccba1ab9),(elt 0x98666b88da492326),(elt 0xfb95511676113498),(elt 0xd2c7af5c6edac530)],[(elt 0x22e2ec084b85bfb5),(elt 0xd515146f1c7a11f5),(elt 0xedb00e820758f25c),(elt 0x51a3836a36cadf0d),(elt 0x106101b2a1c1c37a)]),([(elt 0x23f241dae9fef26d),(elt 0xfd2fdd8cddcc40c7),(elt 0x6b129d144d58004d),(elt 0x5ac941074e7d86e2),(elt 0x4a98a35cc6a68d3f)],[(elt 0xe53e2a901433d790),(elt 0x80c31c83cb39382a),(elt 0x404bafafba06dcbb),(elt 0xaba98be97f6141f3),(elt 0x347d7ec2c35b4c32)],[(elt 0x66a8f8f0ac073573),(elt 0xa95bdb4712548c83),(elt 0x6768b42cea1dfdfb),(elt 0x8f75cb9f24b04197),(elt 0x1a938ad09a837e14)])]
private lemma uCP8:uA1C=uA04.map (triMix (jet0.map (fun r=>shift r 2))):=by decide +kernel
private def uA1D:List V:=uA0x++uA0y++uA0z++uA00++uA01++uA02++uA03++uA04
private def jet0x2:List Trip:=uA05++uA06++uA07++uA08++uA09++uA1A++uA1B++uA1C
private lemma uCP0:jet0x2=uA1D.map (triMix (jet0.map (fun r=>shift r 2))):=by simp only[jet0x2,uA1D,List.map_append,uCP1,uCP2,uCP3,uCP4,uCP5,uCP6,uCP7,uCP8]
private def uA1E:List V:=[[(elt 0xc607f1100a6249c),(elt 0x6e1dd6ead9bbf5cb),(elt 0x249f3f4ead52049d),(elt 0x414a55c3e3f84bac),(elt 0x97bd77d275979b9d),0,0],[(elt 0xb78523e08cd46917),(elt 0x8690494f8b4c8abe),(elt 0x7c62156c57f477c),(elt 0x87ed51b3fd789cc2),(elt 0xc5c300e0db2f0929),0,0],[(elt 0xc2c9bad31f35b210),(elt 0x88759b8a90a089a1),(elt 0xe14fd8df664360f7),(elt 0xb06dc67aaf88ded3),(elt 0x1b24ff5dde8ca742),0,0],[(elt 0x288efcb63c51e68a),(elt 0x688e27432b9146d1),(elt 0xaf99d124b70bbd83),(elt 0x3ad4c81cf872f7d5),(elt 0xa071a8cfb06c213e),0,0]]
private def uA1N:List Trip:=[([(elt 0xc607f1100a6249c),(elt 0x6e1dd6ead9bbf5cb),(elt 0x249f3f4ead52049d),(elt 0x414a55c3e3f84bac),(elt 0x97bd77d275979b9d)],[0,0,0,0,0],[(elt 0x55b707b58e497344),(elt 0x65733ec9dc6645e0),(elt 0x4f771f662a4647ff),(elt 0x8afbba305c69f3aa),(elt 0x2ae8a09512966a4e)]),([(elt 0xb78523e08cd46917),(elt 0x8690494f8b4c8abe),(elt 0x7c62156c57f477c),(elt 0x87ed51b3fd789cc2),(elt 0xc5c300e0db2f0929)],[0,0,0,0,0],[(elt 0x11867c2dc32e02e8),(elt 0x95310cb4cc9df891),(elt 0xabc431aaa26a9208),(elt 0xaea1e11599508b30),(elt 0x277593a7c41e51bf)]),([(elt 0xc2c9bad31f35b210),(elt 0x88759b8a90a089a1),(elt 0xe14fd8df664360f7),(elt 0xb06dc67aaf88ded3),(elt 0x1b24ff5dde8ca742)],[0,0,0,0,0],[(elt 0x68d3b6ca7a23487),(elt 0xf30740c9cdd12ce2),(elt 0xd7c9cbdc6de3b110),(elt 0xa7d80ba4b0a48919),(elt 0x4ffd927fa8a11a3d)]),([(elt 0x288efcb63c51e68a),(elt 0x688e27432b9146d1),(elt 0xaf99d124b70bbd83),(elt 0x3ad4c81cf872f7d5),(elt 0xa071a8cfb06c213e)],[0,0,0,0,0],[(elt 0xebfa7d5317321d27),(elt 0x281df2a6b9d256a6),(elt 0xa4ee71d1ed432048),(elt 0x4a1415f88e05cc06),(elt 0x53a2ef8750ab725d)])]
private lemma uCQA:uA1N=uA1E.map (triMix (jet0.map (fun r=>shift r 3))):=by decide +kernel
private def uA1F:List V:=[[(elt 0x48f76751be4dc68c),(elt 0xd33c872713384fde),(elt 0x9ce9552dc8afd00a),(elt 0x6dae0ebb1fc3bd9a),(elt 0xab3984c0927c9749),(elt 0xcbd3f77a0473dfd5),(elt 0xfaa8dd5fa4d576b0)],[(elt 0x615765afc54fcb6f),(elt 0xf852c20109470fe3),(elt 0xd44a14593cbcf73a),(elt 0x9e1a39f0f87326f1),(elt 0x911b155ed6af37e1),(elt 0x70e6831bf7a2175f),(elt 0xf8b55910778418ee)],[(elt 0x2bf04357376fc82f),(elt 0xfcaf8f868e3cb43f),(elt 0x66e0e7c95160a487),(elt 0x4c01bcb005a7ffb0),(elt 0x54bf6d55b112e745),(elt 0x6687548eee5433f8),(elt 0xbbe18cd551e0c9d6)],[(elt 0x17d34a60f0402c2e),(elt 0x5845823551cc5dd),(elt 0x7275986fe6e84df9),(elt 0x319bb4a38fff4304),(elt 0x6ac6702806bc4872),(elt 0x66509776d8248e97),(elt 0x6b7df0f7975a5f59)]]
private def uA1O:List Trip:=[([(elt 0x48f76751be4dc68c),(elt 0xd33c872713384fde),(elt 0x9ce9552dc8afd00a),(elt 0x6dae0ebb1fc3bd9a),(elt 0xab3984c0927c9749)],[(elt 0xcbd3f77a0473dfd5),(elt 0xfaa8dd5fa4d576b0),(elt 0xabd17f30663638ce),(elt 0x8a6d723592d2563f),(elt 0x3aff3967c659849f)],[(elt 0xb4323aaad1fb6073),(elt 0xc6fc7acba9ee5f0e),(elt 0xd2c7fbbfa7b6aecb),(elt 0x10e04f8029b3b7b7),(elt 0x84f62c2b651c2807)]),([(elt 0x615765afc54fcb6f),(elt 0xf852c20109470fe3),(elt 0xd44a14593cbcf73a),(elt 0x9e1a39f0f87326f1),(elt 0x911b155ed6af37e1)],[(elt 0x70e6831bf7a2175f),(elt 0xf8b55910778418ee),(elt 0x5e3d9a0425787b4b),(elt 0xa675b3716a55a4d3),(elt 0xb180c6483aee5757)],[(elt 0x12a546b7d950598d),(elt 0x15b67f898e56c053),(elt 0xb63d8df49cdbf9e),(elt 0x9914cb159e0f1f80),(elt 0xb9ac2a9b1a443309)]),([(elt 0x2bf04357376fc82f),(elt 0xfcaf8f868e3cb43f),(elt 0x66e0e7c95160a487),(elt 0x4c01bcb005a7ffb0),(elt 0x54bf6d55b112e745)],[(elt 0x6687548eee5433f8),(elt 0xbbe18cd551e0c9d6),(elt 0x634a7f8da0580fa7),(elt 0x6bdbc2527bc057e0),(elt 0x9f7e213cf0253b0e)],[(elt 0x9c15cf372bf15fec),(elt 0xc4ab66f109c6df13),(elt 0x9c85f88cb884f90f),(elt 0x2c2149d2006e5a0f),(elt 0x111e42e36b6b2260)]),([(elt 0x17d34a60f0402c2e),(elt 0x5845823551cc5dd),(elt 0x7275986fe6e84df9),(elt 0x319bb4a38fff4304),(elt 0x6ac6702806bc4872)],[(elt 0x66509776d8248e97),(elt 0x6b7df0f7975a5f59),(elt 0x3c54dc43a1e33989),(elt 0xcb4d3a10d37181c0),(elt 0xa91efa748f50157d)],[(elt 0x586eac27e54da253),(elt 0xf7c7d7bfe18f2367),(elt 0x610b77cd5428904f),(elt 0x334b16ed5c5219da),(elt 0x38bc349ba19ca8dc)])]
private lemma uCQB:uA1O=uA1F.map (triMix (jet0.map (fun r=>shift r 3))):=by decide +kernel
private def uA1G:List V:=[[(elt 0x55b248aa501c8c42),(elt 0xe7e150fbf825d61d),(elt 0x1375090f03cdd843),(elt 0x5aeae66afdcefe07),(elt 0x13fa7565d85f505d),(elt 0x33a194eaa1e82436),(elt 0x1924705aa34635f8)],[(elt 0xa823d6a928f23c3d),(elt 0xec23b9745b86cb3c),(elt 0x4f6c0699a7d1abac),(elt 0xafd138bd4c1aef41),(elt 0x1205aab0b5ae1f0d),(elt 0x8e5f2c0f7f5491fc),(elt 0x98f04cbb3bdfa7c8)],[(elt 0xfda96b26e4adc23e),(elt 0x32d778efd3d6ed56),(elt 0xe223ca7dcf10887f),(elt 0x62164e082d57f4d6),(elt 0x341b77dac125b588),(elt 0x299c0e7be27d2305),(elt 0x2cc26a4b3cda167b)],[(elt 0xed1ea8c4c6f8c5ee),(elt 0x81438d47aacc4232),(elt 0x581c929adcdc6762),(elt 0x4d941e184f0d44ac),(elt 0xb2e8f435289ffb05),(elt 0xef04274b595e2a15),(elt 0x4d4084c3af839d41)]]
private def uA1P:List Trip:=[([(elt 0x55b248aa501c8c42),(elt 0xe7e150fbf825d61d),(elt 0x1375090f03cdd843),(elt 0x5aeae66afdcefe07),(elt 0x13fa7565d85f505d)],[(elt 0x33a194eaa1e82436),(elt 0x1924705aa34635f8),(elt 0xee29ed1bdfdb27d2),(elt 0xd4d4f64611519358),(elt 0x119f070b8d6c4137)],[(elt 0x5dee23b37c341924),(elt 0x4777075cd598c5af),(elt 0xa9be9140fcd31577),(elt 0xde038ccec9b542c7),(elt 0x77ce20acf2c6d65c)]),([(elt 0xa823d6a928f23c3d),(elt 0xec23b9745b86cb3c),(elt 0x4f6c0699a7d1abac),(elt 0xafd138bd4c1aef41),(elt 0x1205aab0b5ae1f0d)],[(elt 0x8e5f2c0f7f5491fc),(elt 0x98f04cbb3bdfa7c8),(elt 0x69d464c5f27216c6),(elt 0x8ac99678a664f099),(elt 0x1c013334a7f9069f)],[(elt 0x89d3f7f726c72900),(elt 0xa77043bd52f016f),(elt 0xe67407d8e4a427b0),(elt 0xa623b0ebffd61f5f),(elt 0xc9cc46d8f01125e9)]),([(elt 0xfda96b26e4adc23e),(elt 0x32d778efd3d6ed56),(elt 0xe223ca7dcf10887f),(elt 0x62164e082d57f4d6),(elt 0x341b77dac125b588)],[(elt 0x299c0e7be27d2305),(elt 0x2cc26a4b3cda167b),(elt 0xbfcd42deb83196d9),(elt 0xe536fad96744356b),(elt 0x6bd72ca0332894c7)],[(elt 0x70cd65d7774b9c5),(elt 0xd8269b0dd38cd160),(elt 0x751c71be4dd45918),(elt 0xf8ed05f9a41fed86),(elt 0x486a823e08bde94a)]),([(elt 0xed1ea8c4c6f8c5ee),(elt 0x81438d47aacc4232),(elt 0x581c929adcdc6762),(elt 0x4d941e184f0d44ac),(elt 0xb2e8f435289ffb05)],[(elt 0xef04274b595e2a15),(elt 0x4d4084c3af839d41),(elt 0xd796ab9c3fd3991f),(elt 0x349755935e91e6b3),(elt 0x811e8dda2f4fcc00)],[(elt 0x48099d5afcc9c172),(elt 0x5aaf93e1c1771278),(elt 0xd2c3dab11b6ca2d7),(elt 0xdddd4dd6c06cf9bd),(elt 0x428d9d4aafeda8b3)])]
private lemma uCQC:uA1P=uA1G.map (triMix (jet0.map (fun r=>shift r 3))):=by decide +kernel
private def uA1H:List V:=[[(elt 0x75833ed65e205e5),(elt 0xdc442e159e128c97),(elt 0x547aa098192452e8),(elt 0xd483d2493aff9eca),(elt 0x7736a02e5a47b874),(elt 0x6922a2240df2801e),(elt 0x22f47b18a90b3ff8)],[(elt 0xf206a790c58d1b72),(elt 0xd98e44953fef26d2),(elt 0xecaa8cebc80b5f8e),(elt 0xb3ba97e07288d0d9),(elt 0x5713b99d63e4b3af),(elt 0xff3891d0a2690d33),(elt 0x57070190102f2905)],[(elt 0xc5ce0e83a0c877b3),(elt 0x574220bbe99ddee2),(elt 0xf945104588c06829),(elt 0x20f8dfddee040498),(elt 0x78e8f33dc1fd7706),(elt 0x6f39692169f98cf1),(elt 0x526e00261dfc874)],[(elt 0xa43dca647e5dbf2d),(elt 0xcb2ad9d52f06728b),(elt 0xfdcf9990d677c836),(elt 0x9dbd9b7581f2cffb),(elt 0x6901f41cacc22f26),(elt 0x5b8b116e60a51a6e),(elt 0x6ad30412a0def641)]]
private def uA1Q:List Trip:=[([(elt 0x75833ed65e205e5),(elt 0xdc442e159e128c97),(elt 0x547aa098192452e8),(elt 0xd483d2493aff9eca),(elt 0x7736a02e5a47b874)],[(elt 0x6922a2240df2801e),(elt 0x22f47b18a90b3ff8),(elt 0x41ec7abb25b248b),(elt 0x2607d355ac98214d),(elt 0xf9c9294dc949cb8d)],[(elt 0xf00b8d607df21249),(elt 0x5439ce1bccf516fc),(elt 0x65b71aa40eded00e),(elt 0x962e23e5f12980ae),(elt 0x30d32cd73efbaf22)]),([(elt 0xf206a790c58d1b72),(elt 0xd98e44953fef26d2),(elt 0xecaa8cebc80b5f8e),(elt 0xb3ba97e07288d0d9),(elt 0x5713b99d63e4b3af)],[(elt 0xff3891d0a2690d33),(elt 0x57070190102f2905),(elt 0x5b8cde42c54082c7),(elt 0xa1846f66f414de67),(elt 0x3b6deecdb1e7522)],[(elt 0x9a905b59460391fc),(elt 0x4d9cddd523e3abc4),(elt 0x499ecf8de7f5fc9b),(elt 0xe9c51572958aa676),(elt 0xa170311d09ff74fb)]),([(elt 0xc5ce0e83a0c877b3),(elt 0x574220bbe99ddee2),(elt 0xf945104588c06829),(elt 0x20f8dfddee040498),(elt 0x78e8f33dc1fd7706)],[(elt 0x6f39692169f98cf1),(elt 0x526e00261dfc874),(elt 0x3eda0177b3c16aea),(elt 0x2b4a5bd2389d5297),(elt 0xc13503befcc0e986)],[(elt 0xd7c6a57c5c8810f7),(elt 0x22b5cf318546bd43),(elt 0xacf2cdd0580f224a),(elt 0x5c461732f53f96f2),(elt 0xbf9ab57fec9f581f)]),([(elt 0xa43dca647e5dbf2d),(elt 0xcb2ad9d52f06728b),(elt 0xfdcf9990d677c836),(elt 0x9dbd9b7581f2cffb),(elt 0x6901f41cacc22f26)],[(elt 0x5b8b116e60a51a6e),(elt 0x6ad30412a0def641),(elt 0x77d7b34356e58388),(elt 0x5e8692cf16d4696b),(elt 0x3dff71157394fe5b)],[(elt 0xcf8e2f22821f44f1),(elt 0x9342b3b86502a56f),(elt 0xb65f1aa6ca13a973),(elt 0x74569d1aebb7a048),(elt 0xef6e44e7d4056cfe)])]
private lemma uCQD:uA1Q=uA1H.map (triMix (jet0.map (fun r=>shift r 3))):=by decide +kernel
private def uA1I:List V:=[[(elt 0x9742102c18985912),(elt 0x4ee33270d5454f2a),(elt 0xeb2db9ea5c054a38),(elt 0xafa3471b60ed6ee0),(elt 0x127d5203321b947d),(elt 0xd148f14444833628),(elt 0xb30597574916f397)],[(elt 0xf0730b25acb07988),(elt 0xd7951973d31e32c0),(elt 0xd320ad5bfba1ea90),(elt 0xa295b476a92ba983),(elt 0xbbd3fc8137f035fd),(elt 0xf22f38cebcd10fa),(elt 0x7c62120243262ac5)],[(elt 0x65e33d2c51e58b53),(elt 0x9a1b794edf008805),(elt 0x48870458bab1994a),(elt 0x9914b4ebf0143d33),(elt 0x4ca2de03a3de7b78),(elt 0xa859826f2204714d),(elt 0x8099d41d032aa795)],[(elt 0x6cea40dccdcca47e),(elt 0x9055d0f970338549),(elt 0x5ee4be0a5a5ba755),(elt 0xcad6a20aa1f74ab2),(elt 0xfe95418c99882e),(elt 0x8c909c2381b96e53),(elt 0xfddf6c1f8732255c)]]
private def uA1R:List Trip:=[([(elt 0x9742102c18985912),(elt 0x4ee33270d5454f2a),(elt 0xeb2db9ea5c054a38),(elt 0xafa3471b60ed6ee0),(elt 0x127d5203321b947d)],[(elt 0xd148f14444833628),(elt 0xb30597574916f397),(elt 0xe0897afc43a6f640),(elt 0xc68da7c45b0d1a54),(elt 0x2f2522efc8ed849a)],[(elt 0x8a6931b4571fffb4),(elt 0x758b82ac4e2cdd8c),(elt 0xb73387782def1a23),(elt 0x57911cbc9b2b7486),(elt 0x6afbf3c8a18e421e)]),([(elt 0xf0730b25acb07988),(elt 0xd7951973d31e32c0),(elt 0xd320ad5bfba1ea90),(elt 0xa295b476a92ba983),(elt 0xbbd3fc8137f035fd)],[(elt 0xf22f38cebcd10fa),(elt 0x7c62120243262ac5),(elt 0xbf061c64b00e4d4a),(elt 0x65df12b18835716a),(elt 0x45128fb14be0a04e)],[(elt 0x5d6c32814752ea1),(elt 0xcf3c99676cdddcfd),(elt 0xc11eb183c47c9b4b),(elt 0x8c62e73cbeb5b500),(elt 0xdb321bc951e3b5c8)]),([(elt 0x65e33d2c51e58b53),(elt 0x9a1b794edf008805),(elt 0x48870458bab1994a),(elt 0x9914b4ebf0143d33),(elt 0x4ca2de03a3de7b78)],[(elt 0xa859826f2204714d),(elt 0x8099d41d032aa795),(elt 0x32a617e7a59ddbc6),(elt 0xbc3fc92a6ec5dd7e),(elt 0x5325c0dddd0bd0e5)],[(elt 0xbb08b93e9345f42d),(elt 0x9925610f6e197c6d),(elt 0x9c5736173ecd1db4),(elt 0x4528630fd8939137),(elt 0xb1bbfc217cece1d5)]),([(elt 0x6cea40dccdcca47e),(elt 0x9055d0f970338549),(elt 0x5ee4be0a5a5ba755),(elt 0xcad6a20aa1f74ab2),(elt 0xfe95418c99882e)],[(elt 0x8c909c2381b96e53),(elt 0xfddf6c1f8732255c),(elt 0x8cd5d71456cc9215),(elt 0xd5ca1bd4eaab3bce),(elt 0x549459102fca3295)],[(elt 0x724ddffe43b9b924),(elt 0x6bfdad7a482e256b),(elt 0x7c4912a13f531d1e),(elt 0x11730a3325ff142e),(elt 0x7eb60baad21a250c)])]
private lemma uCQE:uA1R=uA1I.map (triMix (jet0.map (fun r=>shift r 3))):=by decide +kernel
private def uA1J:List V:=[[(elt 0xcfa7aaeb0286c8f3),(elt 0x203e2903f102bba0),(elt 0xee8ff287dc0309a3),(elt 0x7689e9dc5a66e3f6),(elt 0x45b2ab0f130bbdc4),(elt 0x7c0d16a53d6cf866),(elt 0x783169294a9dcda8)],[(elt 0x5eceaf70248a98),(elt 0x9a3ca9d2d7bd5ebb),(elt 0xbd39a85e7ff47191),(elt 0x6a13dd70f3bb73c),(elt 0x4e2dca91cdf90aa7),(elt 0xa1532cdde005ca4f),(elt 0x48d22d37cf7cef3c)],[(elt 0x1eaf934d0b877d57),(elt 0x79659507b52958d6),(elt 0xe9689e2b759575ba),(elt 0xb8615717f16cab94),(elt 0xae37f1db1b0351e),(elt 0x70c287cbebba04fd),(elt 0xdf82d3f6ebec29c9)],[(elt 0x300098dbe3a82a68),(elt 0x86ce235c7ae27513),(elt 0xbf10755b0c1d1d),(elt 0xf8402e39b9cb7f51),(elt 0xddd62d024428c5f2),(elt 0x9a2e59876b407642),(elt 0x5534485a2c348770)]]
private def uA1S:List Trip:=[([(elt 0xcfa7aaeb0286c8f3),(elt 0x203e2903f102bba0),(elt 0xee8ff287dc0309a3),(elt 0x7689e9dc5a66e3f6),(elt 0x45b2ab0f130bbdc4)],[(elt 0x7c0d16a53d6cf866),(elt 0x783169294a9dcda8),(elt 0x24a408afbfc11f8e),(elt 0xcd448d425c24bf64),(elt 0xc53cac958be47419)],[(elt 0xc4032e1ea545719e),(elt 0xac1766932b2f19d8),(elt 0x1c39bf4f3b86c22c),(elt 0x43856e681ac59a65),(elt 0xc77107ae00f4401b)]),([(elt 0x5eceaf70248a98),(elt 0x9a3ca9d2d7bd5ebb),(elt 0xbd39a85e7ff47191),(elt 0x6a13dd70f3bb73c),(elt 0x4e2dca91cdf90aa7)],[(elt 0xa1532cdde005ca4f),(elt 0x48d22d37cf7cef3c),(elt 0x422b318eda24440),(elt 0xeb02a76c06ee81a0),(elt 0x98d9cbb17973ae63)],[(elt 0xdda45d86363c67b0),(elt 0xb3f1f54c947bad39),(elt 0x27c2ac2bc6b340f3),(elt 0x9ffe2d8a6b53502b),(elt 0xbc197844a36359ec)]),([(elt 0x1eaf934d0b877d57),(elt 0x79659507b52958d6),(elt 0xe9689e2b759575ba),(elt 0xb8615717f16cab94),(elt 0xae37f1db1b0351e)],[(elt 0x70c287cbebba04fd),(elt 0xdf82d3f6ebec29c9),(elt 0x32c43cb3f736a9),(elt 0xb2cea5e787cbd3c6),(elt 0x60a8998afe148fff)],[(elt 0x6869021f3534bb55),(elt 0xc71be78c3e49d817),(elt 0xf25136557ca2a806),(elt 0x38e26f3eb2f00e7c),(elt 0x4e0040eb93391dbc)]),([(elt 0x300098dbe3a82a68),(elt 0x86ce235c7ae27513),(elt 0xbf10755b0c1d1d),(elt 0xf8402e39b9cb7f51),(elt 0xddd62d024428c5f2)],[(elt 0x9a2e59876b407642),(elt 0x5534485a2c348770),(elt 0xefdff67dac39b956),(elt 0x109536d0c6c4a1bd),(elt 0xbde448b0e66bb226)],[(elt 0xad5b9c476677638f),(elt 0x5ea68bdcee54634a),(elt 0xf379e8297ab4b14c),(elt 0x9e0f62033de918ad),(elt 0xcea2c533422b6fd2)])]
private lemma uCQF:uA1S=uA1J.map (triMix (jet0.map (fun r=>shift r 3))):=by decide +kernel
private def uA1K:List V:=[[(elt 0xe4a45cde719a404e),(elt 0x5bf893e691e2bd10),(elt 0x29de9004182682e),(elt 0x24dcb28d7ac6cc31),(elt 0x5be7c759a0d5b8a3),(elt 0x617bdc6cf9ff1e62),(elt 0x3df5a092d9445f5e)],[(elt 0xe6b6e3577663bad5),(elt 0xf1664f11e881a2f9),(elt 0xc023e5e6666aafdc),(elt 0x6596b5c8ebe172e9),(elt 92439053419108787),(elt 0xf74aa6b27cd5b3f1),(elt 0xe70b621f44e1d552)],[(elt 0x3d9026b7171b5159),(elt 0x29ecfe4bd3b01e72),(elt 0x519c6a042909b62b),(elt 0x454608aa67a13777),(elt 0xbfd4949a06af093),(elt 0x53f52b4dd8574883),(elt 0x3cfa542966483e65)],[(elt 0xf5dd53e25ecb3baa),(elt 0xd471210382c13111),(elt 0x7f758e97f30e029),(elt 0xc84b56ef1cf10bc1),(elt 0x769b148ac8155fa5),(elt 0xdd3c5e1f89598908),(elt 0xa70df34702992c6e)]]
private def uA1T:List Trip:=[([(elt 0xe4a45cde719a404e),(elt 0x5bf893e691e2bd10),(elt 0x29de9004182682e),(elt 0x24dcb28d7ac6cc31),(elt 0x5be7c759a0d5b8a3)],[(elt 0x617bdc6cf9ff1e62),(elt 0x3df5a092d9445f5e),(elt 0x9b11374da7e2c54e),(elt 0x78f314d9a569431b),(elt 0xa16a74fc689f2be7)],[(elt 0xbbbecdccc79abf42),(elt 0xdd0f3d44e875f261),(elt 0xb70c22038fb79ae3),(elt 0x82692a4c1832011b),(elt 0x1e16f061a63d6d6)]),([(elt 0xe6b6e3577663bad5),(elt 0xf1664f11e881a2f9),(elt 0xc023e5e6666aafdc),(elt 0x6596b5c8ebe172e9),(elt 92439053419108787)],[(elt 0xf74aa6b27cd5b3f1),(elt 0xe70b621f44e1d552),(elt 0x2b8a9b4f20d3678a),(elt 0x674c60186b4dfdb1),(elt 0xcb47f5d3dd1de8d3)],[(elt 0xe0fa049aa23bbb5b),(elt 0x81eb21d08fe2e47f),(elt 0xa8b7e235ef3734bb),(elt 0x34e3b3524a94bdfb),(elt 0x1d286c33c4cf098)]),([(elt 0x3d9026b7171b5159),(elt 0x29ecfe4bd3b01e72),(elt 0x519c6a042909b62b),(elt 0x454608aa67a13777),(elt 0xbfd4949a06af093)],[(elt 0x53f52b4dd8574883),(elt 0x3cfa542966483e65),(elt 0x55879acf44526a14),(elt 0x23b21f5f929bf966),(elt 0xca44163fdf4db267)],[(elt 0x767354fd530be186),(elt 0xbed778968df2c8d),(elt 0x70294e12f291cb18),(elt 0x4639c1eda2eb50ff),(elt 0x323f8fd798f630a4)]),([(elt 0xf5dd53e25ecb3baa),(elt 0xd471210382c13111),(elt 0x7f758e97f30e029),(elt 0xc84b56ef1cf10bc1),(elt 0x769b148ac8155fa5)],[(elt 0xdd3c5e1f89598908),(elt 0xa70df34702992c6e),(elt 0x50b17da7cab56b4a),(elt 0x2bbd4c0af0a49daf),(elt 0x54aed7cf163461fd)],[(elt 0xc9da85d592e920be),(elt 0xd25659dfb5e3f8bb),(elt 0x7230d3336a5c1d61),(elt 0x6385b2237ffe6135),(elt 0xaef8cfaa1a4e964e)])]
private lemma uCQG:uA1T=uA1K.map (triMix (jet0.map (fun r=>shift r 3))):=by decide +kernel
private def uA1L:List V:=[[(elt 0x6c74489e488e5964),(elt 0xe253dbed5e9f9923),(elt 0x318c6e983e7e7cac),(elt 0x33e88500bf47dd03),(elt 0xa300e782c9d6e239),(elt 0x3d3ba2df958d762a),(elt 0x5573b7a42eda1b31)],[(elt 0x24e6d85ee70bd741),(elt 0x95aed3946812adbc),(elt 0xaf094b681bd4f78d),(elt 0x47c4509aae06d832),(elt 0x8f4b37d091023e5d),(elt 0x617a95434eeac180),(elt 0xbd6f0e6fedc4e2b8)],[(elt 0x77a40cb49c123d2f),(elt 0x825688ae6511d718),(elt 0xe9711aa079ed9591),(elt 0xbd5499407f322420),(elt 0x3693c044a6acfcc7),(elt 0x47ba601cb8c3cf47),(elt 0xc52819558139be0e)],[(elt 0xfe2776b061abc02),(elt 0x3f5105ec1509ee3a),(elt 0x232f85ee3c19487f),(elt 0x5dc7c36ebcca007a),(elt 0x98b4f40f9e9cb77f),(elt 0xc1b6692a5307b593),(elt 0x7936c2eb97d020ec)]]
private def uA1U:List Trip:=[([(elt 0x6c74489e488e5964),(elt 0xe253dbed5e9f9923),(elt 0x318c6e983e7e7cac),(elt 0x33e88500bf47dd03),(elt 0xa300e782c9d6e239)],[(elt 0x3d3ba2df958d762a),(elt 0x5573b7a42eda1b31),(elt 0x6d3e358dc08d3673),(elt 0xa2d102a41abf3e9d),(elt 0xb5d61d70546bc753)],[(elt 0xbc4cdd5b9d334d),(elt 0xcf51525450f962b0),(elt 0x4ee7e39a06a47daf),(elt 0x5af74a458d7c0174),(elt 0x1bdf5ed19f1d1d6b)]),([(elt 0x24e6d85ee70bd741),(elt 0x95aed3946812adbc),(elt 0xaf094b681bd4f78d),(elt 0x47c4509aae06d832),(elt 0x8f4b37d091023e5d)],[(elt 0x617a95434eeac180),(elt 0xbd6f0e6fedc4e2b8),(elt 0x6e3b199cc2987ea3),(elt 0x86a5eb943ba23c96),(elt 0xc70a2a6e8190ffdc)],[(elt 0xa16f4f4efcf90861),(elt 0xcfab299d7f5c2a5d),(elt 0x1d9b27f5f5864bbf),(elt 0xaed2ac36c45ed92b),(elt 0xc58220b4a64da37d)]),([(elt 0x77a40cb49c123d2f),(elt 0x825688ae6511d718),(elt 0xe9711aa079ed9591),(elt 0xbd5499407f322420),(elt 0x3693c044a6acfcc7)],[(elt 0x47ba601cb8c3cf47),(elt 0xc52819558139be0e),(elt 0x46dd40c4cd918e1),(elt 0x1a878dec81a6971d),(elt 0x4f12b6fc85fe81b8)],[(elt 0xc4c4d253c7fc0307),(elt 0x4596986113302ae9),(elt 0x458c1fe8af80d8ba),(elt 0x49c7a1c8ba6b731),(elt 0x6f46f5b24d868de1)]),([(elt 0xfe2776b061abc02),(elt 0x3f5105ec1509ee3a),(elt 0x232f85ee3c19487f),(elt 0x5dc7c36ebcca007a),(elt 0x98b4f40f9e9cb77f)],[(elt 0xc1b6692a5307b593),(elt 0x7936c2eb97d020ec),(elt 0x1b720c3b0f7e2f04),(elt 0x3a933409c22b4f3a),(elt 0x24d525075359b885)],[(elt 0xd030ffd5b9609f56),(elt 0x6b8602ab88cee9e2),(elt 0x7fc7cc8cedc87ad3),(elt 0x4abbae7e76090316),(elt 0xe811b2226dd16468)])]
private lemma uCQH:uA1U=uA1L.map (triMix (jet0.map (fun r=>shift r 3))):=by decide +kernel
private def uA1M:List V:=[[(elt 0xfe9c30007c6b74db),(elt 0xd12e111df38775e7),(elt 0xb4a3039aae12acec),(elt 0x13cd66bc0a9ea964),(elt 0x94d5da7ee4792b4),(elt 0x35d9c0158da7d0c6),(elt 0x9fbe865aa787dd38)],[(elt 0xd6aab2bd618b965b),(elt 0xe39a0f0ba0248ad7),(elt 0xad0ddcef2365bdbe),(elt 0x662e11cae8eb68a8),(elt 0x327b56bd1d061dc2),(elt 0x384678c4dd9f9c2b),(elt 0x2c8be7e257266175)]]
private def uA1V:List Trip:=[([(elt 0xfe9c30007c6b74db),(elt 0xd12e111df38775e7),(elt 0xb4a3039aae12acec),(elt 0x13cd66bc0a9ea964),(elt 0x94d5da7ee4792b4)],[(elt 0x35d9c0158da7d0c6),(elt 0x9fbe865aa787dd38),(elt 0x6edbd54ad07de21f),(elt 0x43305b377e5f2ad2),(elt 0xd43e1f7473a1416c)],[(elt 0xa55a682e140d11d8),(elt 0x8e861b577df462a5),(elt 0x3329f4394e403006),(elt 0xe4bdd7203234b150),(elt 0x25d129defc1d9ac3)]),([(elt 0xd6aab2bd618b965b),(elt 0xe39a0f0ba0248ad7),(elt 0xad0ddcef2365bdbe),(elt 0x662e11cae8eb68a8),(elt 0x327b56bd1d061dc2)],[(elt 0x384678c4dd9f9c2b),(elt 0x2c8be7e257266175),(elt 0xcdd92e388e7f2b17),(elt 0x6c5aefbd30b27e90),(elt 0x24e2b2497734c690)],[(elt 0x5bf017e8412ab8ea),(elt 0x85c1e5925040f8ee),(elt 0xe97daa683b3016b3),(elt 0x6865f4f347b7d900),(elt 0xc4a0348ac3c8941a)])]
private lemma uCQI:uA1V=uA1M.map (triMix (jet0.map (fun r=>shift r 3))):=by decide +kernel
private def uA1W:List V:=uA1E++uA1F++uA1G++uA1H++uA1I++uA1J++uA1K++uA1L++uA1M
private def jet0x3:List Trip:=uA1N++uA1O++uA1P++uA1Q++uA1R++uA1S++uA1T++uA1U++uA1V
private lemma uCP9:jet0x3=uA1W.map (triMix (jet0.map (fun r=>shift r 3))):=by simp only[jet0x3,uA1W,List.map_append,uCQA,uCQB,uCQC,uCQD,uCQE,uCQF,uCQG,uCQH,uCQI]
private def uA1X:List V:=[[],[],[],[]]
private def uA1g:List Trip:=[([],[],[]),([],[],[]),([],[],[]),([],[],[])]
private lemma uCQK:uA1g=uA1X.map (triMix (jet0.map (fun r=>shift r 4))):=by decide +kernel
private def uA1Y:List V:=[[],[],[],[]]
private def uA1h:List Trip:=[([],[],[]),([],[],[]),([],[],[]),([],[],[])]
private lemma uCQL:uA1h=uA1Y.map (triMix (jet0.map (fun r=>shift r 4))):=by decide +kernel
private def uA1Z:List V:=[[(elt 0xc830d1dcdbdf0ddb),(elt 0x235f2dfc82befb85),(elt 0xc1d72a35ba88e2e4),(elt 0x40cfd827b23a8fe9),(elt 0xce4668d49352e56),(elt 0x55b707b58e497344),(elt 0x65733ec9dc6645e0)],[(elt 86415623083412049),(elt 0xbe0610317e83868),(elt 0xe8c841ea47db51e3),(elt 0x869b99ee69605be0),(elt 0x76fc575d127240c1),(elt 0x11867c2dc32e02e8),(elt 0x95310cb4cc9df891)],[(elt 0x63574a21c665a836),(elt 0x34f291f7fcdf71b8),(elt 0x1cd922b84648a7dd),(elt 0xf7b0126c21bcf3ef),(elt 0x7d8a139025add920),(elt 0x68d3b6ca7a23487),(elt 0xf30740c9cdd12ce2)],[(elt 0x6eb830b562d19479),(elt 0x80ac6d23466fc96c),(elt 0x7f2ae7950577f574),(elt 0x2e73adfd1ba7f16b),(elt 0xb54db21b1e62e6a4),(elt 0xebfa7d5317321d27),(elt 0x281df2a6b9d256a6)]]
private def uA1i:List Trip:=[([(elt 0xc830d1dcdbdf0ddb),(elt 0x235f2dfc82befb85),(elt 0xc1d72a35ba88e2e4),(elt 0x40cfd827b23a8fe9),(elt 0xce4668d49352e56)],[(elt 0x55b707b58e497344),(elt 0x65733ec9dc6645e0),(elt 0x4f771f662a4647ff),(elt 0x8afbba305c69f3aa),(elt 0x2ae8a09512966a4e)],[(elt 0x739b5b94d8bef4a2),(elt 0x76405a5710e249b5),(elt 0x38c18e05d2d6b907),(elt 0xbbac2e0c83563da9),(elt 0x9cc3e72555c0991a)]),([(elt 86415623083412049),(elt 0xbe0610317e83868),(elt 0xe8c841ea47db51e3),(elt 0x869b99ee69605be0),(elt 0x76fc575d127240c1)],[(elt 0x11867c2dc32e02e8),(elt 0x95310cb4cc9df891),(elt 0xabc431aaa26a9208),(elt 0xaea1e11599508b30),(elt 0x277593a7c41e51bf)],[(elt 0xab777bff89dfe10e),(elt 0xcc9cf3243d472bbb),(elt 0x9a334983ff669706),(elt 0x32ef4963371e6db2),(elt 0x7d5d9096d9f2aad6)]),([(elt 0x63574a21c665a836),(elt 0x34f291f7fcdf71b8),(elt 0x1cd922b84648a7dd),(elt 0xf7b0126c21bcf3ef),(elt 0x7d8a139025add920)],[(elt 0x68d3b6ca7a23487),(elt 0xf30740c9cdd12ce2),(elt 0xd7c9cbdc6de3b110),(elt 0xa7d80ba4b0a48919),(elt 0x4ffd927fa8a11a3d)],[(elt 0x9dc603e7bcba5e46),(elt 0xff3304b604da0424),(elt 0xbdc0aac7d9de7ed2),(elt 0xbc41654b45b0036e),(elt 0x32dcaccefb1ba87)]),([(elt 0x6eb830b562d19479),(elt 0x80ac6d23466fc96c),(elt 0x7f2ae7950577f574),(elt 0x2e73adfd1ba7f16b),(elt 0xb54db21b1e62e6a4)],[(elt 0xebfa7d5317321d27),(elt 0x281df2a6b9d256a6),(elt 0xa4ee71d1ed432048),(elt 0x4a1415f88e05cc06),(elt 0x53a2ef8750ab725d)],[(elt 0xa31b4ffa442c6291),(elt 0xcfabefa2c5a099c3),(elt 0x1890d5031e762291),(elt 0x7036aac7a9d1304b),(elt 0x4e82a76d8f233e16)])]
private lemma uCQM:uA1i=uA1Z.map (triMix (jet0.map (fun r=>shift r 4))):=by decide +kernel
private def uA1a:List V:=[[(elt 0x48cb4f1b8f626067),(elt 0x5edf7b307a43e863),(elt 0x5ccf89127a724892),(elt 0x4ed465fbc44f4a1f),(elt 0xf4928a65dbab1f8d),(elt 0xb4323aaad1fb6073),(elt 0xc6fc7acba9ee5f0e)],[(elt 0xedf0bc984b2eb33a),(elt 0xecf7df2f6001cd37),(elt 0xaa12bdcfc511c442),(elt 0x41e1174a7438ec60),(elt 0x1bc504dc1ba0a5d6),(elt 0x12a546b7d950598d),(elt 0x15b67f898e56c053)],[(elt 0xde2935a7c98f71f9),(elt 0x36487b79450cdc22),(elt 0xb18775f6918d44a7),(elt 0x2bad7ac2564c120b),(elt 0x49f5bd4f71ae802b),(elt 0x9c15cf372bf15fec),(elt 0xc4ab66f109c6df13)],[(elt 0xea105dac1abe1c11),(elt 0xc98e15a2cb368d9b),(elt 0xa6c6cb7548a5cdc0),(elt 0x73d721c00c346d58),(elt 0x717d8b5c60d75784),(elt 0x586eac27e54da253),(elt 0xf7c7d7bfe18f2367)]]
private def uA1j:List Trip:=[([(elt 0x48cb4f1b8f626067),(elt 0x5edf7b307a43e863),(elt 0x5ccf89127a724892),(elt 0x4ed465fbc44f4a1f),(elt 0xf4928a65dbab1f8d)],[(elt 0xb4323aaad1fb6073),(elt 0xc6fc7acba9ee5f0e),(elt 0xd2c7fbbfa7b6aecb),(elt 0x10e04f8029b3b7b7),(elt 0x84f62c2b651c2807)],[(elt 0xb9b30839d726ec8b),(elt 0x8517799cb9102540),(elt 0xa64ebcd979474bee),(elt 0x68de71ee8fcdf785),(elt 0x413e5bc2c8e1ceee)]),([(elt 0xedf0bc984b2eb33a),(elt 0xecf7df2f6001cd37),(elt 0xaa12bdcfc511c442),(elt 0x41e1174a7438ec60),(elt 0x1bc504dc1ba0a5d6)],[(elt 0x12a546b7d950598d),(elt 0x15b67f898e56c053),(elt 0xb63d8df49cdbf9e),(elt 0x9914cb159e0f1f80),(elt 0xb9ac2a9b1a443309)],[(elt 0x7a4b53519a5f511c),(elt 0xa40b3fcfaf6dbbff),(elt 0x96223f3c5547b3f6),(elt 0x4c0658efd327c84),(elt 0x7aea14b5878de4ac)]),([(elt 0xde2935a7c98f71f9),(elt 0x36487b79450cdc22),(elt 0xb18775f6918d44a7),(elt 0x2bad7ac2564c120b),(elt 0x49f5bd4f71ae802b)],[(elt 0x9c15cf372bf15fec),(elt 0xc4ab66f109c6df13),(elt 0x9c85f88cb884f90f),(elt 0x2c2149d2006e5a0f),(elt 0x111e42e36b6b2260)],[(elt 0xa5c7494571a75f2f),(elt 0x9567a0cde045c778),(elt 0x947be73967fa02d3),(elt 0x20a466f30f2013ae),(elt 0x7d9faee34fd217ad)]),([(elt 0xea105dac1abe1c11),(elt 0xc98e15a2cb368d9b),(elt 0xa6c6cb7548a5cdc0),(elt 0x73d721c00c346d58),(elt 0x717d8b5c60d75784)],[(elt 0x586eac27e54da253),(elt 0xf7c7d7bfe18f2367),(elt 0x610b77cd5428904f),(elt 0x334b16ed5c5219da),(elt 0x38bc349ba19ca8dc)],[(elt 0xb1d9d5f9dd7e4f01),(elt 0x1454ae8b75b0ccf4),(elt 0x581e4bf9dc8595cf),(elt 0x3fe841a6727e81fa),(elt 0xf94b4e02dd297779)])]
private lemma uCQN:uA1j=uA1a.map (triMix (jet0.map (fun r=>shift r 4))):=by decide +kernel
private def uA1b:List V:=[[(elt 0x6b86f49ff4dbad4e),(elt 0x2cb81a5a074b7ee8),(elt 0x10ac2d7b22283d33),(elt 0x8ce314063fd9c3ef),(elt 0x238599aec66549a2),(elt 0x5dee23b37c341924),(elt 0x4777075cd598c5af)],[(elt 0x2ce64e6a85d6c587),(elt 0xe5a09531d74b3f4f),(elt 0xee457a3241231f65),(elt 0xf5bfb41a8f4efa29),(elt 0x5d0acd585523e996),(elt 0x89d3f7f726c72900),(elt 0xa77043bd52f016f)],[(elt 0x754fe9d1cb1abc17),(elt 0x4bafa381ac077209),(elt 0xf87005c5cd1a5e5a),(elt 0xc7f84cb1c373c7ee),(elt 0x570db54101ec4d31),(elt 0x70cd65d7774b9c5),(elt 0xd8269b0dd38cd160)],[(elt 0xcaa808d6e27b07d),(elt 0xb2bc6a6896e0e72d),(elt 0x91ff056a77ac86f8),(elt 0x1fdae61936963012),(elt 0x4bbd7f592bf976f5),(elt 0x48099d5afcc9c172),(elt 0x5aaf93e1c1771278)]]
private def uA1k:List Trip:=[([(elt 0x6b86f49ff4dbad4e),(elt 0x2cb81a5a074b7ee8),(elt 0x10ac2d7b22283d33),(elt 0x8ce314063fd9c3ef),(elt 0x238599aec66549a2)],[(elt 0x5dee23b37c341924),(elt 0x4777075cd598c5af),(elt 0xa9be9140fcd31577),(elt 0xde038ccec9b542c7),(elt 0x77ce20acf2c6d65c)],[(elt 0x3cd2c08ee557e217),(elt 0x7e248ebb8f2c0a27),(elt 0x980fbdaf10edc719),(elt 0xa1cdb1ad186eba06),(elt 0x47d3b55c54fd227d)]),([(elt 0x2ce64e6a85d6c587),(elt 0xe5a09531d74b3f4f),(elt 0xee457a3241231f65),(elt 0xf5bfb41a8f4efa29),(elt 0x5d0acd585523e996)],[(elt 0x89d3f7f726c72900),(elt 0xa77043bd52f016f),(elt 0xe67407d8e4a427b0),(elt 0xa623b0ebffd61f5f),(elt 0xc9cc46d8f01125e9)],[(elt 0x8ef8b3f9b3181477),(elt 0x8a2b1fa184d2af77),(elt 0x182741250253f0f8),(elt 0xac5079c1e436510c),(elt 0xf86998d39fbfe0bc)]),([(elt 0x754fe9d1cb1abc17),(elt 0x4bafa381ac077209),(elt 0xf87005c5cd1a5e5a),(elt 0xc7f84cb1c373c7ee),(elt 0x570db54101ec4d31)],[(elt 0x70cd65d7774b9c5),(elt 0xd8269b0dd38cd160),(elt 0x751c71be4dd45918),(elt 0xf8ed05f9a41fed86),(elt 0x486a823e08bde94a)],[(elt 0xce280993ae738bb1),(elt 0x5a5a2900375671d8),(elt 0x6a8d1b8896138d0e),(elt 0xfda859c82d8bdd5e),(elt 0xf5f3174762c016b8)]),([(elt 0xcaa808d6e27b07d),(elt 0xb2bc6a6896e0e72d),(elt 0x91ff056a77ac86f8),(elt 0x1fdae61936963012),(elt 0x4bbd7f592bf976f5)],[(elt 0x48099d5afcc9c172),(elt 0x5aaf93e1c1771278),(elt 0xd2c3dab11b6ca2d7),(elt 0xdddd4dd6c06cf9bd),(elt 0x428d9d4aafeda8b3)],[(elt 0x15655806fec426a7),(elt 0x6c4e74996ea6a5e7),(elt 0xe6cccdbc62e7e877),(elt 0x6d7ff67af4898ad),(elt 0xd535e1bce6de298e)])]
private lemma uCQO:uA1k=uA1b.map (triMix (jet0.map (fun r=>shift r 4))):=by decide +kernel
private def uA1c:List V:=[[(elt 0x8261405ed933796b),(elt 0x2b0b2556735a6de9),(elt 0x17e033430c8ed148),(elt 0x71b4816fab84dbda),(elt 0xed1f7bd42cd325d6),(elt 0xf00b8d607df21249),(elt 0x5439ce1bccf516fc)],[(elt 0x82c333f9b33a015a),(elt 0x464b482ba1ef0b1d),(elt 0xd77cc166e2ad65f1),(elt 0xc9712e3d94c2b0b2),(elt 0x1a8f8e765eef3306),(elt 0x9a905b59460391fc),(elt 0x4d9cddd523e3abc4)],[(elt 0x46000319a1640da1),(elt 0x975703bdb91c7335),(elt 0x1c6101a7b1087336),(elt 0xffa2590ad03a99e3),(elt 0x1d54cd089d06212b),(elt 0xd7c6a57c5c8810f7),(elt 0x22b5cf318546bd43)],[(elt 0x97ae844ec3caff83),(elt 0x8646d7e1e0e7a7de),(elt 0x2b5d864cda1f8470),(elt 0x8731131d6d7617ae),(elt 0xa55673bc4202de67),(elt 0xcf8e2f22821f44f1),(elt 0x9342b3b86502a56f)]]
private def uA1l:List Trip:=[([(elt 0x8261405ed933796b),(elt 0x2b0b2556735a6de9),(elt 0x17e033430c8ed148),(elt 0x71b4816fab84dbda),(elt 0xed1f7bd42cd325d6)],[(elt 0xf00b8d607df21249),(elt 0x5439ce1bccf516fc),(elt 0x65b71aa40eded00e),(elt 0x962e23e5f12980ae),(elt 0x30d32cd73efbaf22)],[(elt 0xa1f2dfa24d1f0feb),(elt 0x5b4870f4b982fed8),(elt 0x19f7ca4d7197593c),(elt 0x88b1d2e276835dc1),(elt 0xe21a8c3819dd2095)]),([(elt 0x82c333f9b33a015a),(elt 0x464b482ba1ef0b1d),(elt 0xd77cc166e2ad65f1),(elt 0xc9712e3d94c2b0b2),(elt 0x1a8f8e765eef3306)],[(elt 0x9a905b59460391fc),(elt 0x4d9cddd523e3abc4),(elt 0x499ecf8de7f5fc9b),(elt 0xe9c51572958aa676),(elt 0xa170311d09ff74fb)],[(elt 0x76ab30b5f65cce96),(elt 0x27aadac78ac9a4a2),(elt 0x12cb83732d6a2dd0),(elt 0x89576159ab527629),(elt 0xb3146a020e7bba5c)]),([(elt 0x46000319a1640da1),(elt 0x975703bdb91c7335),(elt 0x1c6101a7b1087336),(elt 0xffa2590ad03a99e3),(elt 0x1d54cd089d06212b)],[(elt 0xd7c6a57c5c8810f7),(elt 0x22b5cf318546bd43),(elt 0xacf2cdd0580f224a),(elt 0x5c461732f53f96f2),(elt 0xbf9ab57fec9f581f)],[(elt 0x7863852094c033b9),(elt 0x7b0fff9c33bcac8a),(elt 0x3d6ea8ab21336469),(elt 0x9c6a09b2e045d419),(elt 0xb3c0cc1197d71daf)]),([(elt 0x97ae844ec3caff83),(elt 0x8646d7e1e0e7a7de),(elt 0x2b5d864cda1f8470),(elt 0x8731131d6d7617ae),(elt 0xa55673bc4202de67)],[(elt 0xcf8e2f22821f44f1),(elt 0x9342b3b86502a56f),(elt 0xb65f1aa6ca13a973),(elt 0x74569d1aebb7a048),(elt 0xef6e44e7d4056cfe)],[(elt 0x6f12780652b0c22f),(elt 0xa407f20e2d030b59),(elt 0x2a18887dc64289f7),(elt 0x3d1ef27574275c30),(elt 0x3c05fbab3bee00dd)])]
private lemma uCQP:uA1l=uA1c.map (triMix (jet0.map (fun r=>shift r 4))):=by decide +kernel
private def uA1d:List V:=[[(elt 0x16d37a8a13c6cf74),(elt 0xc950a9e611d9260f),(elt 0x391ad5267a156873),(elt 0xece6e2b48d66fc95),(elt 0x6e3a18f0ae0cc368),(elt 0xf92522042d158807),(elt 0x8d000241e9c22f4)],[(elt 0x637c899274648179),(elt 0x1e866bf8b9d89f7f),(elt 0x99942c20aed55c6d),(elt 0xcff1980a5956b04b),(elt 0x7241096b5b1d3220),(elt 0xf5bb5ee6be34c604),(elt 0x9ca27eaf17c9d57a)],[(elt 0x1f0de07411a65ffa),(elt 0x937b5495b5d5d465),(elt 0x391f6cb0b7cf7751),(elt 0xbf08bda258d86d65),(elt 0xfdea4d767ddb2e29),(elt 0xe1e0ea4bd1964c14),(elt 0x9fba18600cfca9f2)],[(elt 0x8d2ed28e47e0a5c2),(elt 0xb4fba9d8b1522f1f),(elt 0xd3c9cf650f9d02ee),(elt 0xb89cfe2c7a955217),(elt 0x54d4bd80381f3e73),(elt 0x3c88895bae4c5df0),(elt 0x4e6175ab3dad739f)]]
private def uA1m:List Trip:=[([(elt 0x16d37a8a13c6cf74),(elt 0xc950a9e611d9260f),(elt 0x391ad5267a156873),(elt 0xece6e2b48d66fc95),(elt 0x6e3a18f0ae0cc368)],[(elt 0xf92522042d158807),(elt 0x8d000241e9c22f4),(elt 0x5c88c78fa75009e0),(elt 0xfa6cfd9fdf6a94d2),(elt 0x7ab1bb80af2e6c07)],[(elt 0xb431900286b9facc),(elt 0xe4e009e59d2e38af),(elt 0x94730dc9935b31),(elt 0x4e512b0b12518fcb),(elt 0x3582b4f91b65c85c)]),([(elt 0x637c899274648179),(elt 0x1e866bf8b9d89f7f),(elt 0x99942c20aed55c6d),(elt 0xcff1980a5956b04b),(elt 0x7241096b5b1d3220)],[(elt 0xf5bb5ee6be34c604),(elt 0x9ca27eaf17c9d57a),(elt 0xce3ebfbead0e21cf),(elt 0x70d1799cd5cbd9d9),(elt 0xb60896ec3ef1b8a3)],[(elt 77149337869478163),(elt 0xc8f2c2eb93a8c990),(elt 0xa0957042e177fc5c),(elt 0xd152833cbd373090),(elt 0x2b39cc69cee6af89)]),([(elt 0x1f0de07411a65ffa),(elt 0x937b5495b5d5d465),(elt 0x391f6cb0b7cf7751),(elt 0xbf08bda258d86d65),(elt 0xfdea4d767ddb2e29)],[(elt 0xe1e0ea4bd1964c14),(elt 0x9fba18600cfca9f2),(elt 0xbae5aff9df1802f8),(elt 0x70a14ec99577820c),(elt 0xb64b3f3165e7dc4)],[0,0,0,0,0]),([(elt 0x8d2ed28e47e0a5c2),(elt 0xb4fba9d8b1522f1f),(elt 0xd3c9cf650f9d02ee),(elt 0xb89cfe2c7a955217),(elt 0x54d4bd80381f3e73)],[(elt 0x3c88895bae4c5df0),(elt 0x4e6175ab3dad739f),(elt 0x7db683384dd117a3),(elt 0x596b6edf7c0cc76a),(elt 0x947c2f9df75afd6e)],[0,0,0,0,0])]
private lemma uCQQ:uA1m=uA1d.map (triMix (jet0.map (fun r=>shift r 4))):=by decide +kernel
private def uA1e:List V:=[[(elt 0xf62e85339cbc058b),(elt 0x70e7d3fba748fff1),(elt 0x604101a179569e8a),(elt 0x408c4e3e52f33e25),(elt 0x1fef8209ffa1c72c),(elt 0x327d2d4fbbe46d64),(elt 0x90ff07cfb3910064)],[(elt 0xc895d38323e6cedf),(elt 0xf082551a89a4b770),(elt 0xf96b53ba06e1a43e),(elt 0x50fa6ebe7a7ef43b),(elt 0x9be2c33cb69241a5),(elt 0x29061432b6f1c8e0),(elt 0x8e9f856a4a67315a)],[(elt 0x5ee0d71eaf59ba7d),(elt 0xa24c29e63c40ed2b),(elt 0x626442da15a10e6b),(elt 0x89fa0d7fb3875b89),(elt 0xf18588916610ae8f),(elt 0x4df9a9b620154f61),(elt 0x15f2f3f4cb551427)],[(elt 0x360090415a4bd304),(elt 0x44a95f4d67c9db5c),(elt 0xc1ac8ee0bdcebf41),(elt 0x27b899fed8f2d070),(elt 0x970c8fc9fedbe9dd),(elt 0xb3b59a19014c5fd8),(elt 0x393e39bb7a2b4dc4)]]
private def uA1n:List Trip:=[([(elt 0xf62e85339cbc058b),(elt 0x70e7d3fba748fff1),(elt 0x604101a179569e8a),(elt 0x408c4e3e52f33e25),(elt 0x1fef8209ffa1c72c)],[(elt 0x327d2d4fbbe46d64),(elt 0x90ff07cfb3910064),(elt 0xc17e469b005d2e74),(elt 0x9ca26d311da99de8),(elt 0xf7bb12d119be101a)],[0,0,0,0,0]),([(elt 0xc895d38323e6cedf),(elt 0xf082551a89a4b770),(elt 0xf96b53ba06e1a43e),(elt 0x50fa6ebe7a7ef43b),(elt 0x9be2c33cb69241a5)],[(elt 0x29061432b6f1c8e0),(elt 0x8e9f856a4a67315a),(elt 0x84a52600c1a1720a),(elt 0x2c6ddfa77ae3624a),(elt 0x185bd2c07dc03613)],[0,0,0,0,0]),([(elt 0x5ee0d71eaf59ba7d),(elt 0xa24c29e63c40ed2b),(elt 0x626442da15a10e6b),(elt 0x89fa0d7fb3875b89),(elt 0xf18588916610ae8f)],[(elt 0x4df9a9b620154f61),(elt 0x15f2f3f4cb551427),(elt 0xa5cf5dc489cf128e),(elt 0xc7448995e7340c10),(elt 0xfd8d12683b833626)],[0,0,0,0,0]),([(elt 0x360090415a4bd304),(elt 0x44a95f4d67c9db5c),(elt 0xc1ac8ee0bdcebf41),(elt 0x27b899fed8f2d070),(elt 0x970c8fc9fedbe9dd)],[(elt 0xb3b59a19014c5fd8),(elt 0x393e39bb7a2b4dc4),(elt 0x137fbcdf7e185e98),(elt 0x8b4c1fdb7bdbed7e),(elt 0xe26f2af217f10d89)],[0,0,0,0,0])]
private lemma uCQR:uA1n=uA1e.map (triMix (jet0.map (fun r=>shift r 4))):=by decide +kernel
private def uA1f:List V:=[[(elt 0xdbf15052aba41c59),(elt 0x6deddb3e70a6016f),(elt 0xd05b834fd058896),(elt 0x812e0332c9cd1c8b),(elt 0xb02916f13698fb8),(elt 0xa842c126bfe1eb3e),(elt 0x251e5ba2d46ac3d2)],[(elt 0x222010933d99841f),(elt 0xc6d6f3ec5bdfaf7f),(elt 0x4b256f4f8e394909),(elt 0x6c5deabd3de6547b),(elt 0x84a9f347137fa381),(elt 0xff8f8b24df2d6be6),(elt 0xf5c30cb8cd15f3e0)],[(elt 0x22e2ec084b85bfb5),(elt 0xd515146f1c7a11f5),(elt 0xedb00e820758f25c),(elt 0x51a3836a36cadf0d),(elt 0x106101b2a1c1c37a),(elt 0x9f55aa026a7ec40f),(elt 0x6506e77e46d54f00)],[(elt 0x66a8f8f0ac073573),(elt 0xa95bdb4712548c83),(elt 0x6768b42cea1dfdfb),(elt 0x8f75cb9f24b04197),(elt 0x1a938ad09a837e14),(elt 0xd0bba0d796c40857),(elt 0x5e4478176636a485)]]
private def uA1o:List Trip:=[([(elt 0xdbf15052aba41c59),(elt 0x6deddb3e70a6016f),(elt 0xd05b834fd058896),(elt 0x812e0332c9cd1c8b),(elt 0xb02916f13698fb8)],[(elt 0xa842c126bfe1eb3e),(elt 0x251e5ba2d46ac3d2),(elt 0xb992f06d89dd4a4b),(elt 0x4da8b57a1ca0abbf),(elt 0x41304ee77596d45)],[0,0,0,0,0]),([(elt 0x222010933d99841f),(elt 0xc6d6f3ec5bdfaf7f),(elt 0x4b256f4f8e394909),(elt 0x6c5deabd3de6547b),(elt 0x84a9f347137fa381)],[(elt 0xff8f8b24df2d6be6),(elt 0xf5c30cb8cd15f3e0),(elt 0x8773bd22ca5a514),(elt 0x5434feec30eac544),(elt 0xc2b964fb9f792c2b)],[0,0,0,0,0]),([(elt 0x22e2ec084b85bfb5),(elt 0xd515146f1c7a11f5),(elt 0xedb00e820758f25c),(elt 0x51a3836a36cadf0d),(elt 0x106101b2a1c1c37a)],[(elt 0x9f55aa026a7ec40f),(elt 0x6506e77e46d54f00),(elt 0xcb5a65fc3afa2bf),(elt 0x80c679770fa25768),(elt 0x3baa5a80c5262a93)],[0,0,0,0,0]),([(elt 0x66a8f8f0ac073573),(elt 0xa95bdb4712548c83),(elt 0x6768b42cea1dfdfb),(elt 0x8f75cb9f24b04197),(elt 0x1a938ad09a837e14)],[(elt 0xd0bba0d796c40857),(elt 0x5e4478176636a485),(elt 0xd74cab766e3baea7),(elt 0x878462e0b32fe02a),(elt 0xd616fe69962025c2)],[0,0,0,0,0])]
private lemma uCQS:uA1o=uA1f.map (triMix (jet0.map (fun r=>shift r 4))):=by decide +kernel
private def uA1p:List V:=uA1X++uA1Y++uA1Z++uA1a++uA1b++uA1c++uA1d++uA1e++uA1f
private def jet0x4:List Trip:=uA1g++uA1h++uA1i++uA1j++uA1k++uA1l++uA1m++uA1n++uA1o
private lemma uCQJ:jet0x4=uA1p.map (triMix (jet0.map (fun r=>shift r 4))):=by simp only[jet0x4,uA1p,List.map_append,uCQK,uCQL,uCQM,uCQN,uCQO,uCQP,uCQQ,uCQR,uCQS]
private def uA1q:List V:=[[],[],[],[]]
private def uA11:List Trip:=[([],[],[]),([],[],[]),([],[],[]),([],[],[])]
private lemma uCQU:uA11=uA1q.map (triMix (jet0.map (fun r=>shift r 5))):=by decide +kernel
private def uA1r:List V:=[[],[],[],[]]
private def uA12:List Trip:=[([],[],[]),([],[],[]),([],[],[]),([],[],[])]
private lemma uCQW:uA12=uA1r.map (triMix (jet0.map (fun r=>shift r 5))):=by decide +kernel
private def uA1t:List V:=[[],[],[],[]]
private def uA14:List Trip:=[([],[],[]),([],[],[]),([],[],[]),([],[],[])]
private lemma uCQX:uA14=uA1t.map (triMix (jet0.map (fun r=>shift r 5))):=by decide +kernel
private def uA1u:List V:=[[],[],[],[]]
private def uA15:List Trip:=[([],[],[]),([],[],[]),([],[],[]),([],[],[])]
private lemma uCQY:uA15=uA1u.map (triMix (jet0.map (fun r=>shift r 5))):=by decide +kernel
private def uA1v:List V:=[[],[],[],[]]
private def uA16:List Trip:=[([],[],[]),([],[],[]),([],[],[]),([],[],[])]
private lemma uCQZ:uA16=uA1v.map (triMix (jet0.map (fun r=>shift r 5))):=by decide +kernel
private def uA1w:List V:=[[],[],[],[]]
private def uA17:List Trip:=[([],[],[]),([],[],[]),([],[],[]),([],[],[])]
private lemma uCQa:uA17=uA1w.map (triMix (jet0.map (fun r=>shift r 5))):=by decide +kernel
private def uA1x:List V:=[[(elt 0x734c13b07a0a77b3),(elt 0x7d5b828850b0ff78),(elt 0xebbb40f78abf13c3),(elt 0xadfde1234441e054),(elt 0x104a48480ea02e19),(elt 0x739b5b94d8bef4a2),(elt 0x76405a5710e249b5)],[(elt 0xf06d9dceaa41e8a5),(elt 0x539ee7c87b140987),(elt 0xf200e3d6972ba84),(elt 0xfcb39ea06b7e6cd9),(elt 0x6d3a8d256f120d6b),(elt 0xab777bff89dfe10e),(elt 0xcc9cf3243d472bbb)],[(elt 0x5ae8537542d3b839),(elt 0x69f796f62e5d59f),(elt 0x26b299eee1d51f4c),(elt 0x35892dc64de4133b),(elt 0xbadf4fd26ab29c11),(elt 0x9dc603e7bcba5e46),(elt 0xff3304b604da0424)],[(elt 0x4ec556a5edf5e4d4),(elt 0x259cd8d1758356f4),(elt 0x1ff919972820abd),(elt 0x481864ec59f3d344),(elt 0xeaca24372540d862),(elt 0xa31b4ffa442c6291),(elt 0xcfabefa2c5a099c3)]]
private def uA18:List Trip:=[([(elt 0x734c13b07a0a77b3),(elt 0x7d5b828850b0ff78),(elt 0xebbb40f78abf13c3),(elt 0xadfde1234441e054),(elt 0x104a48480ea02e19)],[(elt 0x739b5b94d8bef4a2),(elt 0x76405a5710e249b5),(elt 0x38c18e05d2d6b907),(elt 0xbbac2e0c83563da9),(elt 0x9cc3e72555c0991a)],[0,0,0,0,0]),([(elt 0xf06d9dceaa41e8a5),(elt 0x539ee7c87b140987),(elt 0xf200e3d6972ba84),(elt 0xfcb39ea06b7e6cd9),(elt 0x6d3a8d256f120d6b)],[(elt 0xab777bff89dfe10e),(elt 0xcc9cf3243d472bbb),(elt 0x9a334983ff669706),(elt 0x32ef4963371e6db2),(elt 0x7d5d9096d9f2aad6)],[0,0,0,0,0]),([(elt 0x5ae8537542d3b839),(elt 0x69f796f62e5d59f),(elt 0x26b299eee1d51f4c),(elt 0x35892dc64de4133b),(elt 0xbadf4fd26ab29c11)],[(elt 0x9dc603e7bcba5e46),(elt 0xff3304b604da0424),(elt 0xbdc0aac7d9de7ed2),(elt 0xbc41654b45b0036e),(elt 0x32dcaccefb1ba87)],[0,0,0,0,0]),([(elt 0x4ec556a5edf5e4d4),(elt 0x259cd8d1758356f4),(elt 0x1ff919972820abd),(elt 0x481864ec59f3d344),(elt 0xeaca24372540d862)],[(elt 0xa31b4ffa442c6291),(elt 0xcfabefa2c5a099c3),(elt 0x1890d5031e762291),(elt 0x7036aac7a9d1304b),(elt 0x4e82a76d8f233e16)],[0,0,0,0,0])]
private lemma uCQb:uA18=uA1x.map (triMix (jet0.map (fun r=>shift r 5))):=by decide +kernel
private def uA1y:List V:=[[(elt 0xf67e03511ea11cfa),(elt 0x3ce8615c98be19bc),(elt 0xdd47f9d43bdbec58),(elt 0xdf270359076c078d),(elt 0x30ca157f194a5001),(elt 0xb9b30839d726ec8b),(elt 0x8517799cb9102540)],[(elt 0xf4a249b480cdaf50),(elt 0x3d6e7026de1c9c63),(elt 0xa3678a2b071232f9),(elt 0xb393f22d11b03261),(elt 0xa442aa84dea36fff),(elt 0x7a4b53519a5f511c),(elt 0xa40b3fcfaf6dbbff)],[(elt 0x2590aba91521f434),(elt 0xd2e91478f51ccc30),(elt 0x579e6b91f56dba88),(elt 0xffa6e6ab55c4026c),(elt 0xb38d5283a8ba2b9a),(elt 0xa5c7494571a75f2f),(elt 0x9567a0cde045c778)],[(elt 0x1eee065e673b3c57),(elt 0x6798b267947f2e8e),(elt 0xe00654f604acefd4),(elt 0x15437dd84632f5d3),(elt 0x2ccdefc155da625b),(elt 0xb1d9d5f9dd7e4f01),(elt 0x1454ae8b75b0ccf4)]]
private def uA19:List Trip:=[([(elt 0xf67e03511ea11cfa),(elt 0x3ce8615c98be19bc),(elt 0xdd47f9d43bdbec58),(elt 0xdf270359076c078d),(elt 0x30ca157f194a5001)],[(elt 0xb9b30839d726ec8b),(elt 0x8517799cb9102540),(elt 0xa64ebcd979474bee),(elt 0x68de71ee8fcdf785),(elt 0x413e5bc2c8e1ceee)],[0,0,0,0,0]),([(elt 0xf4a249b480cdaf50),(elt 0x3d6e7026de1c9c63),(elt 0xa3678a2b071232f9),(elt 0xb393f22d11b03261),(elt 0xa442aa84dea36fff)],[(elt 0x7a4b53519a5f511c),(elt 0xa40b3fcfaf6dbbff),(elt 0x96223f3c5547b3f6),(elt 0x4c0658efd327c84),(elt 0x7aea14b5878de4ac)],[0,0,0,0,0]),([(elt 0x2590aba91521f434),(elt 0xd2e91478f51ccc30),(elt 0x579e6b91f56dba88),(elt 0xffa6e6ab55c4026c),(elt 0xb38d5283a8ba2b9a)],[(elt 0xa5c7494571a75f2f),(elt 0x9567a0cde045c778),(elt 0x947be73967fa02d3),(elt 0x20a466f30f2013ae),(elt 0x7d9faee34fd217ad)],[0,0,0,0,0]),([(elt 0x1eee065e673b3c57),(elt 0x6798b267947f2e8e),(elt 0xe00654f604acefd4),(elt 0x15437dd84632f5d3),(elt 0x2ccdefc155da625b)],[(elt 0xb1d9d5f9dd7e4f01),(elt 0x1454ae8b75b0ccf4),(elt 0x581e4bf9dc8595cf),(elt 0x3fe841a6727e81fa),(elt 0xf94b4e02dd297779)],[0,0,0,0,0])]
private lemma uCQc:uA19=uA1y.map (triMix (jet0.map (fun r=>shift r 5))):=by decide +kernel
private def uA1z:List V:=[[(elt 0x13fc0cea787b547c),(elt 0xf81166e63c1f31b3),(elt 0xe9ed26e066ad0a8),(elt 0xcfc19f360492aaa4),(elt 0x5f26be86d3abb93),(elt 0x3cd2c08ee557e217),(elt 0x7e248ebb8f2c0a27)],[(elt 0x1f758fbe7d16d0bd),(elt 0x74282d6842f7179f),(elt 0xa0c0d9e7c39291af),(elt 0x60d74dbe7a7e78bf),(elt 0xc36be238a335dcb3),(elt 0x8ef8b3f9b3181477),(elt 0x8a2b1fa184d2af77)],[(elt 0xe926feff39752589),(elt 0x6eeb90f72e0a638d),(elt 0x7c9ce84d313e69a7),(elt 0xc6ffb89aad490797),(elt 0x995d5575dd01a37),(elt 0xce280993ae738bb1),(elt 0x5a5a2900375671d8)],[(elt 0x19612502042d28e9),(elt 0x8c1221c8d3d55c3e),(elt 0xa57c78450467b3c6),(elt 0xe401d0c3ccd1811f),(elt 0x78ee31c38c6eb38c),(elt 0x15655806fec426a7),(elt 0x6c4e74996ea6a5e7)]]
private def uA2A:List Trip:=[([(elt 0x13fc0cea787b547c),(elt 0xf81166e63c1f31b3),(elt 0xe9ed26e066ad0a8),(elt 0xcfc19f360492aaa4),(elt 0x5f26be86d3abb93)],[(elt 0x3cd2c08ee557e217),(elt 0x7e248ebb8f2c0a27),(elt 0x980fbdaf10edc719),(elt 0xa1cdb1ad186eba06),(elt 0x47d3b55c54fd227d)],[0,0,0,0,0]),([(elt 0x1f758fbe7d16d0bd),(elt 0x74282d6842f7179f),(elt 0xa0c0d9e7c39291af),(elt 0x60d74dbe7a7e78bf),(elt 0xc36be238a335dcb3)],[(elt 0x8ef8b3f9b3181477),(elt 0x8a2b1fa184d2af77),(elt 0x182741250253f0f8),(elt 0xac5079c1e436510c),(elt 0xf86998d39fbfe0bc)],[0,0,0,0,0]),([(elt 0xe926feff39752589),(elt 0x6eeb90f72e0a638d),(elt 0x7c9ce84d313e69a7),(elt 0xc6ffb89aad490797),(elt 0x995d5575dd01a37)],[(elt 0xce280993ae738bb1),(elt 0x5a5a2900375671d8),(elt 0x6a8d1b8896138d0e),(elt 0xfda859c82d8bdd5e),(elt 0xf5f3174762c016b8)],[0,0,0,0,0]),([(elt 0x19612502042d28e9),(elt 0x8c1221c8d3d55c3e),(elt 0xa57c78450467b3c6),(elt 0xe401d0c3ccd1811f),(elt 0x78ee31c38c6eb38c)],[(elt 0x15655806fec426a7),(elt 0x6c4e74996ea6a5e7),(elt 0xe6cccdbc62e7e877),(elt 0x6d7ff67af4898ad),(elt 0xd535e1bce6de298e)],[0,0,0,0,0])]
private lemma uCQd:uA2A=uA1z.map (triMix (jet0.map (fun r=>shift r 5))):=by decide +kernel
private def uA10:List V:=[[(elt 0xbc4cdd5b9d334d),(elt 0xcf51525450f962b0),(elt 0x4ee7e39a06a47daf),(elt 0x5af74a458d7c0174),(elt 0x1bdf5ed19f1d1d6b),(elt 0xa1f2dfa24d1f0feb),(elt 0x5b4870f4b982fed8)],[(elt 0xa16f4f4efcf90861),(elt 0xcfab299d7f5c2a5d),(elt 0x1d9b27f5f5864bbf),(elt 0xaed2ac36c45ed92b),(elt 0xc58220b4a64da37d),(elt 0x76ab30b5f65cce96),(elt 0x27aadac78ac9a4a2)],[(elt 0xc4c4d253c7fc0307),(elt 0x4596986113302ae9),(elt 0x458c1fe8af80d8ba),(elt 0x49c7a1c8ba6b731),(elt 0x6f46f5b24d868de1),(elt 0x7863852094c033b9),(elt 0x7b0fff9c33bcac8a)],[(elt 0xd030ffd5b9609f56),(elt 0x6b8602ab88cee9e2),(elt 0x7fc7cc8cedc87ad3),(elt 0x4abbae7e76090316),(elt 0xe811b2226dd16468),(elt 0x6f12780652b0c22f),(elt 0xa407f20e2d030b59)]]
private def uA2B:List Trip:=[([(elt 0xbc4cdd5b9d334d),(elt 0xcf51525450f962b0),(elt 0x4ee7e39a06a47daf),(elt 0x5af74a458d7c0174),(elt 0x1bdf5ed19f1d1d6b)],[(elt 0xa1f2dfa24d1f0feb),(elt 0x5b4870f4b982fed8),(elt 0x19f7ca4d7197593c),(elt 0x88b1d2e276835dc1),(elt 0xe21a8c3819dd2095)],[0,0,0,0,0]),([(elt 0xa16f4f4efcf90861),(elt 0xcfab299d7f5c2a5d),(elt 0x1d9b27f5f5864bbf),(elt 0xaed2ac36c45ed92b),(elt 0xc58220b4a64da37d)],[(elt 0x76ab30b5f65cce96),(elt 0x27aadac78ac9a4a2),(elt 0x12cb83732d6a2dd0),(elt 0x89576159ab527629),(elt 0xb3146a020e7bba5c)],[0,0,0,0,0]),([(elt 0xc4c4d253c7fc0307),(elt 0x4596986113302ae9),(elt 0x458c1fe8af80d8ba),(elt 0x49c7a1c8ba6b731),(elt 0x6f46f5b24d868de1)],[(elt 0x7863852094c033b9),(elt 0x7b0fff9c33bcac8a),(elt 0x3d6ea8ab21336469),(elt 0x9c6a09b2e045d419),(elt 0xb3c0cc1197d71daf)],[0,0,0,0,0]),([(elt 0xd030ffd5b9609f56),(elt 0x6b8602ab88cee9e2),(elt 0x7fc7cc8cedc87ad3),(elt 0x4abbae7e76090316),(elt 0xe811b2226dd16468)],[(elt 0x6f12780652b0c22f),(elt 0xa407f20e2d030b59),(elt 0x2a18887dc64289f7),(elt 0x3d1ef27574275c30),(elt 0x3c05fbab3bee00dd)],[0,0,0,0,0])]
private lemma uCQe:uA2B=uA10.map (triMix (jet0.map (fun r=>shift r 5))):=by decide +kernel
private def uA1s:List V:=[[(elt 0xa55a682e140d11d8),(elt 0x8e861b577df462a5),(elt 0x3329f4394e403006),(elt 0xe4bdd7203234b150),(elt 0x25d129defc1d9ac3),(elt 0xb431900286b9facc),(elt 0xe4e009e59d2e38af)],[(elt 0x5bf017e8412ab8ea),(elt 0x85c1e5925040f8ee),(elt 0xe97daa683b3016b3),(elt 0x6865f4f347b7d900),(elt 0xc4a0348ac3c8941a),(elt 77149337869478163),(elt 0xc8f2c2eb93a8c990)]]
private def uA13:List Trip:=[([(elt 0xa55a682e140d11d8),(elt 0x8e861b577df462a5),(elt 0x3329f4394e403006),(elt 0xe4bdd7203234b150),(elt 0x25d129defc1d9ac3)],[(elt 0xb431900286b9facc),(elt 0xe4e009e59d2e38af),(elt 0x94730dc9935b31),(elt 0x4e512b0b12518fcb),(elt 0x3582b4f91b65c85c)],[0,0,0,0,0]),([(elt 0x5bf017e8412ab8ea),(elt 0x85c1e5925040f8ee),(elt 0xe97daa683b3016b3),(elt 0x6865f4f347b7d900),(elt 0xc4a0348ac3c8941a)],[(elt 77149337869478163),(elt 0xc8f2c2eb93a8c990),(elt 0xa0957042e177fc5c),(elt 0xd152833cbd373090),(elt 0x2b39cc69cee6af89)],[0,0,0,0,0])]
private lemma uCQV:uA13=uA1s.map (triMix (jet0.map (fun r=>shift r 5))):=by decide +kernel
private def uA2C:List V:=uA1q++uA1r++uA1t++uA1u++uA1v++uA1w++uA1x++uA1y++uA1z++uA10++uA1s
private def jet0x5:List Trip:=uA11++uA12++uA14++uA15++uA16++uA17++uA18++uA19++uA2A++uA2B++uA13
private lemma uCQT:jet0x5=uA2C.map (triMix (jet0.map (fun r=>shift r 5))):=by simp only[jet0x5,uA2C,List.map_append,uCQU,uCQW,uCQX,uCQY,uCQZ,uCQa,uCQb,uCQc,uCQd,uCQe,uCQV]
private lemma close0 (v:List F)(q:F)(h:∀r∈jet0,see η v q r=0):
 val η (vp v 0) [1,0,0,0,0]=0:=by
 have h0:=transport η v q _ h 0 _ _ uCPi;have h1:=transport η v q _ h 1 _ _ uCPr;have h2:=transport η v q _ h 2 _ _ uCP0;have h3:=transport η v q _ h 3 _ _ uCP9;have h4:=transport η v q _ h 4 _ _ uCQJ;have h5:=transport η v q _ h 5 _ _ uCQT
 have a:evs η (vp v 0) q (col jet0x0 0)=val η (vp v 0) [1,0,0,0,0]:=by
  rw[show (col jet0x0 0)=[1,0,0,0,0]::List.replicate 30 nil5 by decide +kernel,evs,evs_zero η _ _ _ (by simp),mul_zero,add_zero]
 have b:evs η (vp v 1) q (pplus (col jet0x0 1) (col jet0x1 0))=0:=by
  apply evs_zero;decide +kernel
 have c:evs η (vp v 2) q (pplus (pplus (List.replicate (2^0) []++(col jet0x0 2)) (col jet0x1 1)) (col jet0x2 0))=0:=by
  apply evs_zero;decide +kernel
 have d:evs η (vp v 3) q (pplus (pplus (List.replicate (2^1) []++(col jet0x1 2)) (col jet0x2 1)) (col jet0x3 0))=0:=by
  apply evs_zero;decide +kernel
 have e:evs η (vp v 4) q (pplus (pplus (List.replicate (2^2) []++(col jet0x2 2)) (col jet0x3 1)) (col jet0x4 0))=0:=by
  apply evs_zero;decide +kernel
 have f:evs η (vp v 5) q (pplus (pplus (List.replicate (2^3) []++(col jet0x3 2)) (col jet0x4 1)) (col jet0x5 0))=0:=by
  apply evs_zero;decide +kernel
 have g:evs η (vp v 6) q (pplus (List.replicate (2^4) []++(col jet0x4 2)) (col jet0x5 1))=0:=by
  apply evs_zero;decide +kernel
 have i:evs η (vp v 7) q (List.replicate (2^5) []++(col jet0x5 2))=0:=by
  apply evs_zero;decide +kernel
 simp only[evs_plus,evs_pad] at a b c d e f g i h0 h1 h2 h3 h4 h5;linear_combination h0 + h1 + h2 + h3 + h4 + h5 - a - b - c - d - e - f - g - i
private def jet1:List Trip:=[(a0,nil5,c0),(a1,nil5,c1),(a2,nil5,c2),(a3,nil5,c3),(a4,nil5,c4),(a5,nil5,c5),(a6,nil5,c6)]
private def uA2G:List V:=[[1,0,0,0,0,(elt 0xa040e2c0793478e),(elt 0x9c02ac0b4d6d082d)]]
private def uA2H:List Trip:=[([1,0,0,0,0],[0,0,0,0,0],[(elt 0xfd62cfa1716fe4f3),(elt 0xe0b377ebf8bd47b2),(elt 0x35cda6fe27b55477),(elt 0x36ef20ad2039505e),(elt 0xf262fae7a03bc7b8)])]
private lemma uCQi:uA2H=uA2G.map (triMix (jet1.map (fun r=>shift r 0))):=by decide +kernel
private def uA2I:List V:=uA2G
private def jet1x0:List Trip:=uA2H
private lemma uCQh:jet1x0=uA2I.map (triMix (jet1.map (fun r=>shift r 0))):=by simp only[jet1x0,uA2I,List.map_append,uCQi]
private def uCQk:List V:=[]
private def jet1x1:List Trip:=[]
private lemma uCQj:jet1x1=uCQk.map (triMix (jet1.map (fun r=>shift r 1))):=by
 rfl
private def uA2J:List V:=[[(elt 0xfd62cfa1716fe4f3),(elt 0xe0b377ebf8bd47b2),(elt 0x35cda6fe27b55477),(elt 0x36ef20ad2039505e),(elt 0xf262fae7a03bc7b8),(elt 0x63d9c6134ada697),(elt 0xa554f0311ce3a506)]]
private def uA2K:List Trip:=[([(elt 0xfd62cfa1716fe4f3),(elt 0xe0b377ebf8bd47b2),(elt 0x35cda6fe27b55477),(elt 0x36ef20ad2039505e),(elt 0xf262fae7a03bc7b8)],[0,0,0,0,0],[(elt 0x9ad64421b8528544),(elt 0x2c07398a93aa1fb3),(elt 0xda3145b243daf04),(elt 0x9e3ad8732bbbd509),(elt 0x947a7d69785e104)])]
private lemma uCQm:uA2K=uA2J.map (triMix (jet1.map (fun r=>shift r 2))):=by decide +kernel
private def uA2L:List V:=uA2J
private def jet1x2:List Trip:=uA2K
private lemma uCQl:jet1x2=uA2L.map (triMix (jet1.map (fun r=>shift r 2))):=by simp only[jet1x2,uA2L,List.map_append,uCQm]
private def uCQo:List V:=[]
private def jet1x3:List Trip:=[]
private lemma uCQn:jet1x3=uCQo.map (triMix (jet1.map (fun r=>shift r 3))):=by
 rfl
private def uA2M:List V:=[[(elt 0x9ad64421b8528544),(elt 0x2c07398a93aa1fb3),(elt 0xda3145b243daf04),(elt 0x9e3ad8732bbbd509),(elt 0x947a7d69785e104),(elt 0x5585a9437a000628),0]]
private def uA2N:List Trip:=[([(elt 0x9ad64421b8528544),(elt 0x2c07398a93aa1fb3),(elt 0xda3145b243daf04),(elt 0x9e3ad8732bbbd509),(elt 0x947a7d69785e104)],[0,0,0,0,0],[0,0,0,0,0])]
private lemma uCQq:uA2N=uA2M.map (triMix (jet1.map (fun r=>shift r 4))):=by decide +kernel
private def uA2O:List V:=uA2M
private def jet1x4:List Trip:=uA2N
private lemma uCQp:jet1x4=uA2O.map (triMix (jet1.map (fun r=>shift r 4))):=by simp only[jet1x4,uA2O,List.map_append,uCQq]
private lemma close1 (v:List F)(h:∀r∈jet1,see η v 1 r=0):
 val η (vp v 0) [1,0,0,0,0]=0:=by
 have h0:=transport η v 1 _ h 0 _ _ uCQh;have h1:=transport η v 1 _ h 1 _ _ uCQj;have h2:=transport η v 1 _ h 2 _ _ uCQl;have h3:=transport η v 1 _ h 3 _ _ uCQn;have h4:=transport η v 1 _ h 4 _ _ uCQp
 have a:evs η (vp v 0) 1 (col jet1x0 0)=val η (vp v 0) [1,0,0,0,0]:=by
  rw[show (col jet1x0 0)=[1,0,0,0,0]::List.replicate 0 nil5 by decide +kernel,evs,evs_zero η _ _ _ (by simp),mul_zero,add_zero]
 have b:evs η (vp v 1) 1 (pplus (col jet1x0 1) (col jet1x1 0))=0:=by
  apply evs_zero;decide +kernel
 have c:evs η (vp v 2) 1 (pplus (pplus (col jet1x0 2) (col jet1x1 1)) (col jet1x2 0))=0:=by
  apply evs_zero;decide +kernel
 have d:evs η (vp v 3) 1 (pplus (pplus (col jet1x1 2) (col jet1x2 1)) (col jet1x3 0))=0:=by
  apply evs_zero;decide +kernel
 have e:evs η (vp v 4) 1 (pplus (pplus (col jet1x2 2) (col jet1x3 1)) (col jet1x4 0))=0:=by
  apply evs_zero;decide +kernel
 have f:evs η (vp v 5) 1 (pplus (col jet1x3 2) (col jet1x4 1))=0:=by
  apply evs_zero;decide +kernel
 have g:evs η (vp v 6) 1 (col jet1x4 2)=0:=by
  apply evs_zero;decide +kernel
 simp only[evs_plus,evs_pad,one_pow] at a b c d e f g h0 h1 h2 h3 h4;linear_combination h0 + h1 + h2 + h3 + h4 - a - b - c - d - e - f - g
private def jet2:List Trip:=[(nil5,b0,c0),(nil5,b1,c1),(nil5,b2,c2),(nil5,b3,c3),(nil5,b4,c4),(nil5,b5,c5),(nil5,b6,c6)]
private def uA2P:List V:=[[(elt 0x854c95bac4b57b63),(elt 0x50e5869eb148fd47),(elt 0x410decbe04307d33),(elt 0x806b3f469f0104b7),(elt 0xa51687488666ca80),1,0]]
private def uA2Q:List Trip:=[([0,0,0,0,0],[1,0,0,0,0],[(elt 0x7a66180d4c365ae2),(elt 0x8d703636950eee69),(elt 0x30196be688ea0470),(elt 0xa5cecd3f9ece3d1b),(elt 0x562f8e7b002de83d)])]
private lemma uCQs:uA2Q=uA2P.map (triMix (jet2.map (fun r=>shift r 0))):=by decide +kernel
private def uA2R:List V:=uA2P
private def jet2x0:List Trip:=uA2Q
private lemma uCQr:jet2x0=uA2R.map (triMix (jet2.map (fun r=>shift r 0))):=by simp only[jet2x0,uA2R,List.map_append,uCQs]
private def uA2S:List V:=[[(elt 0x7d586be3aab8548c),(elt 0x1d9e3f8edf2d9261),(elt 0x8c76ea966d4b7571),(elt 0x13976fdf7f3a9a7d),(elt 0x8e60a989b1884c96),(elt 0x7a66180d4c365ae2),(elt 0x8d703636950eee69)]]
private def uA2T:List Trip:=[([0,0,0,0,0],[(elt 0x7a66180d4c365ae2),(elt 0x8d703636950eee69),(elt 0x30196be688ea0470),(elt 0xa5cecd3f9ece3d1b),(elt 0x562f8e7b002de83d)],[(elt 0xf10b1989882890fe),0,(elt 0xede72a1a262f329d),(elt 0x5619738f3a7915ed),(elt 0x5bc34bd80d5497aa)])]
private lemma uCQu:uA2T=uA2S.map (triMix (jet2.map (fun r=>shift r 1))):=by decide +kernel
private def uA2U:List V:=uA2S
private def jet2x1:List Trip:=uA2T
private lemma uCQt:jet2x1=uA2U.map (triMix (jet2.map (fun r=>shift r 1))):=by simp only[jet2x1,uA2U,List.map_append,uCQu]
private def uA2V:List V:=[[(elt 0xa2461a991c961f25),(elt 0x5be0e83b29c7b6a),(elt 0xdeb67eea0b42274c),(elt 0xf531c3c5e05a44cd),(elt 0x443066f928465e5e),(elt 0xf10b1989882890fe),0]]
private def uA2W:List Trip:=[([0,0,0,0,0],[(elt 0xf10b1989882890fe),0,(elt 0xede72a1a262f329d),(elt 0x5619738f3a7915ed),(elt 0x5bc34bd80d5497aa)],[0,0,0,0,0])]
private lemma uCQw:uA2W=uA2V.map (triMix (jet2.map (fun r=>shift r 2))):=by decide +kernel
private def uA2X:List V:=uA2V
private def jet2x2:List Trip:=uA2W
private lemma uCQv:jet2x2=uA2X.map (triMix (jet2.map (fun r=>shift r 2))):=by simp only[jet2x2,uA2X,List.map_append,uCQw]
private lemma close2 (v:List F)(h:∀r∈jet2,see η v 1 r=0):
 val η (vp v 1) [1,0,0,0,0]=0:=by
 have h0:=transport η v 1 _ h 0 _ _ uCQr;have h1:=transport η v 1 _ h 1 _ _ uCQt;have h2:=transport η v 1 _ h 2 _ _ uCQv
 have a:evs η (vp v 0) 1 (col jet2x0 0)=0:=by
  apply evs_zero;decide +kernel
 have b:evs η (vp v 1) 1 (pplus (col jet2x0 1) (col jet2x1 0))=val η (vp v 1) [1,0,0,0,0]:=by
  rw[show (pplus (col jet2x0 1) (col jet2x1 0))=[1,0,0,0,0]::List.replicate 0 nil5 by decide +kernel,evs,evs_zero η _ _ _ (by simp),mul_zero,add_zero]
 have c:evs η (vp v 2) 1 (pplus (pplus (col jet2x0 2) (col jet2x1 1)) (col jet2x2 0))=0:=by
  apply evs_zero;decide +kernel
 have d:evs η (vp v 3) 1 (pplus (col jet2x1 2) (col jet2x2 1))=0:=by
  apply evs_zero;decide +kernel
 have e:evs η (vp v 4) 1 (col jet2x2 2)=0:=by
  apply evs_zero;decide +kernel
 simp only[evs_plus,evs_pad,one_pow] at a b c d e h0 h1 h2;linear_combination h0 + h1 + h2 - a - b - c - d - e
private def jet3:List Trip:=[(nil5,nil5,c0),(nil5,nil5,c1),(nil5,nil5,c2),(nil5,nil5,c3),(nil5,nil5,c4),(nil5,nil5,c5),(nil5,nil5,c6)]
private def uA2Y:List V:=[[(elt 0xaa500a60a6f430d1),(elt 0x77c3987e0816ac6c),(elt 0x6f638ee842b4fbbd),(elt 0x4108a05263caaaea),(elt 0x2f0b5cfd1524fade),0,0]]
private def uA2Z:List Trip:=[([0,0,0,0,0],[0,0,0,0,0],[1,0,0,0,0])]
private lemma uCQy:uA2Z=uA2Y.map (triMix (jet3.map (fun r=>shift r 0))):=by decide +kernel
private def uA2a:List V:=uA2Y
private def jet3x0:List Trip:=uA2Z
private lemma uCQx:jet3x0=uA2a.map (triMix (jet3.map (fun r=>shift r 0))):=by simp only[jet3x0,uA2a,List.map_append,uCQy]
private lemma close3 (v:List F)(h:∀r∈jet3,see η v 1 r=0):
 val η (vp v 2) [1,0,0,0,0]=0:=by
 have h0:=transport η v 1 _ h 0 _ _ uCQx
 have a:evs η (vp v 0) 1 (col jet3x0 0)=0:=by
  apply evs_zero;decide +kernel
 have b:evs η (vp v 1) 1 (col jet3x0 1)=0:=by
  apply evs_zero;decide +kernel
 have c:evs η (vp v 2) 1 (col jet3x0 2)=val η (vp v 2) [1,0,0,0,0]:=by
  rw[show (col jet3x0 2)=[1,0,0,0,0]::List.replicate 0 nil5 by decide +kernel,evs,evs_zero η _ _ _ (by simp),mul_zero,add_zero]
 simp only[evs_plus,evs_pad,one_pow] at a b c h0;linear_combination h0 - a - b - c
private lemma vp_scale (w:List F)(r:F)(j:ℕ):
 vp (w.map (r*·)) j=(vp w j).map ((r^(2^j))*·):=by
 simp [vp,List.map_map,Function.comp_def,mul_pow]
private lemma uAX0 (v:List F):val η v nil5=0:=by
 have z:=evs_zero η v 1 [nil5] (by simp)
 simpa [evs] using z
private lemma scale0 (x y z q r k:F)(w:List F)(a b c:V)(d:k*x=r)(e:k*y=r^2)(f:k*z=q*r^4)(g:Good η x y z w a b c):see η (w.map (r*·)) q (a,b,c)=0:=by
 unfold Good at g
 have h:=congrArg (k*·) g
 simp only[mul_add,<-mul_assoc,d,e,f,mul_zero,zero_mul,zero_add,add_zero] at h
 simp only[see,vp_scale,scale_vars,uAX0,mul_zero,zero_add,add_zero]
 norm_num only[Nat.reducePow]
 linear_combination h
private lemma scale1 (x y z q r k:F)(w:List F)(a b c:V)(d:k*x=r)(e:k*y=0)(f:k*z=q*r^4)(g:Good η x y z w a b c):see η (w.map (r*·)) q (a,nil5,c)=0:=by
 unfold Good at g
 have h:=congrArg (k*·) g
 simp only[mul_add,<-mul_assoc,d,e,f,mul_zero,zero_mul,zero_add,add_zero] at h
 simp only[see,vp_scale,scale_vars,uAX0,mul_zero,zero_add,add_zero]
 norm_num only[Nat.reducePow]
 linear_combination h
private lemma scale2 (x y z q r k:F)(w:List F)(a b c:V)(d:k*x=0)(e:k*y=r^2)(f:k*z=q*r^4)(g:Good η x y z w a b c):see η (w.map (r*·)) q (nil5,b,c)=0:=by
 unfold Good at g
 have h:=congrArg (k*·) g
 simp only[mul_add,<-mul_assoc,d,e,f,mul_zero,zero_mul,zero_add,add_zero] at h
 simp only[see,vp_scale,scale_vars,uAX0,mul_zero,zero_add,add_zero]
 norm_num only[Nat.reducePow]
 linear_combination h
private lemma scale3 (x y z q r k:F)(w:List F)(a b c:V)(d:k*x=0)(e:k*y=0)(f:k*z=q*r^4)(g:Good η x y z w a b c):see η (w.map (r*·)) q (nil5,nil5,c)=0:=by
 unfold Good at g
 have h:=congrArg (k*·) g
 simp only[mul_add,<-mul_assoc,d,e,f,mul_zero,zero_mul,zero_add,add_zero] at h
 simp only[see,vp_scale,scale_vars,uAX0,mul_zero,zero_add,add_zero]
 norm_num only[Nat.reducePow]
 linear_combination h
private lemma kill [IsAlgClosed F](w:List F)(x y z:F)(s:z≠0)(f:∀ (r:F),r≠0 -> ∀ j:ℕ,val η (vp (w.map (r*·)) j) [1,0,0,0,0]≠0)(g:Good η x y z w a0 b0 c0)(i:Good η x y z w a1 b1 c1)(l:Good η x y z w a2 b2 c2)(m:Good η x y z w a3 b3 c3)(n:Good η x y z w a4 b4 c4)(o:Good η x y z w a5 b5 c5)(p:Good η x y z w a6 b6 c6):False:=by
 by_cases e:x=0
 .by_cases yn:y=0
  .let r:F:=1
   have d:r≠0:=one_ne_zero
   let k:F:=1/z
   let q:F:=1
   have ha:k*x=0:=by rw[e,mul_zero]
   have b:k*y=0:=by rw[yn,mul_zero]
   have c:k*z=q*r^4:=by simp [k,r,q,s]
   apply f r d 2
   apply close3 η _
   simp only[jet3,List.mem_cons,List.not_mem_nil,or_false]
   rintro a (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
   .exact scale3 η x y z q r k w a0 b0 c0 ha b c g
   .exact scale3 η x y z q r k w a1 b1 c1 ha b c i
   .exact scale3 η x y z q r k w a2 b2 c2 ha b c l
   .exact scale3 η x y z q r k w a3 b3 c3 ha b c m
   .exact scale3 η x y z q r k w a4 b4 c4 ha b c n
   .exact scale3 η x y z q r k w a5 b5 c5 ha b c o
   .exact scale3 η x y z q r k w a6 b6 c6 ha b c p
  obtain ⟨r,hr⟩:=IsAlgClosed.exists_pow_nat_eq (z/y) (show 0<2 by decide)
  have d:r≠0:=by intro h;rw[h,zero_pow (by decide:2≠(0:ℕ))] at hr;exact div_ne_zero s yn hr.symm
  let k:F:=r^2/y
  let q:F:=1
  have ha:k*x=0:=by rw[e,mul_zero]
  have b:k*y=r^2:=by exact div_mul_cancel₀ _ yn
  have c:k*z=q*r^4:=by unfold k q;rw[show r^4=(r^2)^2 by ring,hr];ring
  apply f r d 1
  apply close2 η _
  simp only[jet2,List.mem_cons,List.not_mem_nil,or_false]
  rintro a (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  .exact scale2 η x y z q r k w a0 b0 c0 ha b c g
  .exact scale2 η x y z q r k w a1 b1 c1 ha b c i
  .exact scale2 η x y z q r k w a2 b2 c2 ha b c l
  .exact scale2 η x y z q r k w a3 b3 c3 ha b c m
  .exact scale2 η x y z q r k w a4 b4 c4 ha b c n
  .exact scale2 η x y z q r k w a5 b5 c5 ha b c o
  .exact scale2 η x y z q r k w a6 b6 c6 ha b c p
 by_cases yn:y=0
 .obtain ⟨r,hr⟩:=IsAlgClosed.exists_pow_nat_eq (z/x) (show 0<3 by decide)
  have d:r≠0:=by intro h;rw[h,zero_pow (by decide:3≠(0:ℕ))] at hr;exact div_ne_zero s e hr.symm
  let k:F:=r/x
  let q:F:=1
  have ha:k*x=r:=by exact div_mul_cancel₀ _ e
  have b:k*y=0:=by rw[yn,mul_zero]
  have c:k*z=q*r^4:=by unfold k q;rw[show r^4=r*r^3 by ring,hr];ring
  apply f r d 0
  apply close1 η _
  simp only[jet1,List.mem_cons,List.not_mem_nil,or_false]
  rintro a (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  .exact scale1 η x y z q r k w a0 b0 c0 ha b c g
  .exact scale1 η x y z q r k w a1 b1 c1 ha b c i
  .exact scale1 η x y z q r k w a2 b2 c2 ha b c l
  .exact scale1 η x y z q r k w a3 b3 c3 ha b c m
  .exact scale1 η x y z q r k w a4 b4 c4 ha b c n
  .exact scale1 η x y z q r k w a5 b5 c5 ha b c o
  .exact scale1 η x y z q r k w a6 b6 c6 ha b c p
 let r:=y/x
 have d:r≠0:=div_ne_zero yn e
 let k:F:=r/x
 let q:F:=(k*z)/r^4
 have ha:k*x=r:=by exact div_mul_cancel₀ _ e
 have b:k*y=r^2:=by unfold k r;ring
 have c:k*z=q*r^4:=by exact (div_mul_cancel₀ _ (pow_ne_zero 4 d)).symm
 apply f r d 0
 apply close0 η _ q
 simp only[jet0,List.mem_cons,List.not_mem_nil,or_false]
 rintro a (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
 .exact scale0 η x y z q r k w a0 b0 c0 ha b c g
 .exact scale0 η x y z q r k w a1 b1 c1 ha b c i
 .exact scale0 η x y z q r k w a2 b2 c2 ha b c l
 .exact scale0 η x y z q r k w a3 b3 c3 ha b c m
 .exact scale0 η x y z q r k w a4 b4 c4 ha b c n
 .exact scale0 η x y z q r k w a5 b5 c5 ha b c o
 .exact scale0 η x y z q r k w a6 b6 c6 ha b c p
lemma uCbT [IsAlgClosed F](U:F[X])(x y z:F)(a:linear η row21=U+C x*U^64+C y*U^128+C z*U^256)(bound:U.natDegree<16384):False:=by
 have b:z≠0:=by
  intro zz;rw[zz,map_zero,zero_mul,add_zero] at a;exact A67.uA91 η U x y a (by omega)
 obtain ⟨g0,g1,g2,g3,g4,g5,g6⟩:=conseq η U x y z a bound;apply kill η _ x y z b _ g0 g1 g2 g3 g4 g5 g6;intro r hr j;simp [seed,vp,val,hr,pow_ne_zero _ hr]
end
end ProximityPrize.SubmissionBinaryLower.ucG.A74
