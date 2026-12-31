import ProximityPrize.SubmissionLower.TicketRows
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 18000
set_option synthInstance.maxSize 512
section TicketCost18
noncomputable section
namespace Aster71.Biv.TicketCost18
abbrev Vec:=ℕ×ℕ×ℕ×ℕ×ℕ×ℕ
def plus (u v:Vec):Vec:=
 (u.1+v.1,u.2.1+v.2.1,u.2.2.1+v.2.2.1,u.2.2.2.1+v.2.2.2.1,
  u.2.2.2.2.1+v.2.2.2.2.1,u.2.2.2.2.2+v.2.2.2.2.2)
def times(c:ℕ)(v:Vec):Vec:=
 (c*v.1,c*v.2.1,c*v.2.2.1,c*v.2.2.2.1,c*v.2.2.2.2.1,c*v.2.2.2.2.2)
def poly(v:Vec)(q:ℕ):ℕ:=
 v.1+q*(v.2.1+q*(v.2.2.1+q*(v.2.2.2.1+q*(v.2.2.2.2.1+q*v.2.2.2.2.2))))
theorem poly_plus(u v:Vec)(q:ℕ):poly (plus u v) q=poly u q+poly v q:=by
 simp only[poly,plus]
 ring
theorem poly_times(c:ℕ)(v:Vec)(q:ℕ):poly (times c v) q=c*poly v q:=by
 simp only[poly,times]
 ring
def basis(d i:ℕ):Vec:=
 match d with
 | 3=>(20*(i^3+6*i^2+11*i+6),20*(3*i^2+12*i+11),20*(3*i+6),20,0,0)
 | 4=>(5*(i^4+10*i^3+35*i^2+50*i+24),5*(4*i^3+30*i^2+70*i+50),
   5*(6*i^2+30*i+35),5*(4*i+10),5,0)
 | _=>(i^5+15*i^4+85*i^3+225*i^2+274*i+120,5*i^4+60*i^3+255*i^2+450*i+274,
   10*i^3+90*i^2+255*i+225,10*i^2+60*i+85,5*i+15,1)
theorem poly_basis(d i q:ℕ)(hd:d=3∨d=4∨d=5):
 poly (basis d i) q=120*chooseFast d (q+i):=by
 rw[chooseFast_eq]
 have h:=Nat.mul_div_cancel' (Nat.factorial_dvd_ascFactorial (q+i+1) d)
 rcases hd with rfl|rfl|rfl
 · rw[show (120:ℕ)=20*Nat.factorial 3 from rfl,Nat.mul_assoc,h]
   simp only[poly,basis,Nat.ascFactorial]
   ring
 · rw[show (120:ℕ)=5*Nat.factorial 4 from rfl,Nat.mul_assoc,h]
   simp only[poly,basis,Nat.ascFactorial]
   ring
 · rw[show (120:ℕ)=Nat.factorial 5 from rfl,h]
   simp only[poly,basis,Nat.ascFactorial]
   ring
def emit(d:ℕ):ℕ→List Note→Vec×Vec
 | _,[]=>((0,0,0,0,0,0),(0,0,0,0,0,0))
 | i,x::xs=>
  let e:=emit d (i-1) xs
  let t:=basis d i
  (plus (times x.1 t) e.1,plus (times x.2 t) e.2)
theorem emit_eval(d i q:ℕ)(xs:List Note)(hlen:xs.length≤ i)(hd:d=3∨d=4∨d=5):
 (poly (emit d i xs).1 q,poly (emit d i xs).2 q)=amplify 120 (tune d xs (q+i)):=by
 induction xs generalizing i with
 | nil=>simp[poly,emit,tune,amplify,quiet]
 | cons x xs ih=>
  rw[List.length_cons] at hlen
  specialize ih (i-1) (by omega)
  rw[tune,if_neg (by omega : q+i≠0),show q+i-1=q+(i-1) by omega]
  simp only[emit,poly_plus,poly_times,poly_basis d i q hd,amplify,blend,Prod.mk.injEq] at *
  rw[ih.1,ih.2]
  constructor<;>ring
def unpack(p i:ℕ):Vec:=
 let x:=Nat.shiftRight p (Nat.mul 182 i)
 (Nat.mod x 137438953472,Nat.mod (Nat.shiftRight x 37) 68719476736,
  Nat.mod (Nat.shiftRight x 73) 8589934592,Nat.mod (Nat.shiftRight x 106) 1073741824,
  Nat.mod (Nat.shiftRight x 136) 67108864,Nat.mod (Nat.shiftRight x 162) 1048576)
def verify(d:ℕ)(p:Note):ℕ→List (List Note)→Bool
 | _,[]=>true
 | i,x::xs=>decide (x.length≤9 ∧ emit d 9 x=(unpack p.1 i,unpack p.2 i)) && verify d p (i+1) xs
def value(p i q:ℕ):ℕ:=Nat.div (poly (unpack p i) q) 120
theorem verify_sound(d i r q:ℕ)(p:Note)(xs:List (List Note))(hd:d=3∨d=4∨d=5)
 (h:verify d p i xs=true)(hr:r<xs.length):
 (value p.1 (i+r) q,value p.2 (i+r) q)=toneAt d (q+9) xs r:=by
 induction xs generalizing i r with
 | nil=>simp at hr
 | cons x xs ih=>
  rw[verify,Bool.and_eq_true,decide_eq_true_eq] at h
  cases r with
  | zero=>
   have ht:=emit_eval d 9 q x h.1.1 hd
   rw[h.1.2] at ht
   simp only[Prod.mk.injEq,amplify] at ht
   rw[toneAt,shortTune_eq]
   exact Prod.ext (by change poly (unpack p.1 i) q / 120=_
                      rw[ht.1,Nat.mul_div_cancel_left _ (by decide:0<120)])
     (by change poly (unpack p.2 i) q / 120=_
         rw[ht.2,Nat.mul_div_cancel_left _ (by decide:0<120)])
  | succ r=>
   rw[toneAt,show i+r.succ=i+1+r by omega]
   exact ih _ _ h.2 (by simpa using hr)
def accepted(c:Channel)(p:Note):Bool:=
 decide (0<c.period ∧ c.table.length=c.period ∧ (c.power=3∨c.power=4∨c.power=5)) &&
 verify c.power p 0 c.table
def charge(c:Channel)(p:Note)(n i:ℕ):Note:=
 if 9≤n then (value p.1 i (n-9),value p.2 i (n-9))
 else toneAt c.power n c.table i
theorem charge_eq(c:Channel)(p:Note)(n i:ℕ)(h:accepted c p=true):
 charge c p n (i%c.period)=toneAt c.power n c.table (i%c.period):=by
 rw[accepted,Bool.and_eq_true,decide_eq_true_eq] at h
 unfold charge
 split_ifs with hn
 · have ht:=verify_sound c.power 0 (i%c.period) (n-9) p c.table h.1.2.2 h.2
    (by rw[h.1.2.1];exact Nat.mod_lt i h.1.1)
   rwa[Nat.zero_add,Nat.sub_add_cancel hn] at ht
 · rfl
def laneFee(n m:ℕ)(c:Channel)(p:Note):Note:=
 let s:=c.slope*n
 let b:=m-s
 if s≤m then amplify (chooseFast c.order n)
  (charge c p (b/c.period) (b%c.period)) else quiet
theorem laneFee_eq(n m:ℕ)(c:Channel)(p:Note)(h:accepted c p=true):
 laneFee n m c p=c.calcAt n m:=by
 unfold laneFee Channel.calcAt
 dsimp only
 rw[charge_eq _ _ _ _ h]
local infixl:65 " +ₚ " => Nat.add
local infixl:65 " -ₚ " => Nat.sub
local infixl:70 " *ₚ " => Nat.mul
local infixl:70 " /ₚ " => Nat.div
local infixl:70 " %ₚ " => Nat.mod
def atom {α:Sort _}(n:ℕ)(f:ℕ→α):α:=Nat.casesOn (Nat.add n 1) (f 0) f
def valF(p i q:ℕ):ℕ:=
 atom (Nat.shiftRight p (182 *ₚ i)) fun x=>
 (x %ₚ 137438953472 +ₚ q *ₚ
   ((Nat.shiftRight x 37) %ₚ 68719476736 +ₚ q *ₚ
    ((Nat.shiftRight x 73) %ₚ 8589934592 +ₚ q *ₚ
      ((Nat.shiftRight x 106) %ₚ 1073741824 +ₚ q *ₚ
       ((Nat.shiftRight x 136) %ₚ 67108864 +ₚ q *ₚ
         ((Nat.shiftRight x 162) %ₚ 1048576)))))) /ₚ 120
theorem valF_eq(p i q:ℕ):valF p i q=value p i q:=rfl
theorem zeroV(i q:ℕ):value 0 i q=0:=by
 simp[value,poly,unpack,show ∀ k,Nat.mod 0 k=0 from Nat.zero_mod,show ∀ k,Nat.div 0 k=0 from Nat.zero_div]
def checkedLane(c:Channel)(s o k p q:ℕ):Bool:=
 decide (c.slope=s ∧ c.order=o ∧ c.period=k) && accepted c (p,q)
theorem sealed(c:Channel)(s o k p q n m:ℕ)(h:checkedLane c s o k p q=true)
 (ht:s*n≤m→9≤(m-s*n)/k):
 c.calcAt n m=if s*n≤m then amplify (chooseFast o n)
   (value p ((m-s*n)%k) ((m-s*n)/k-9),value q ((m-s*n)%k) ((m-s*n)/k-9)) else quiet:=by
 rw[checkedLane,Bool.and_eq_true,decide_eq_true_eq] at h
 rw[←laneFee_eq n m c (p,q) h.2]
 simp only[laneFee,charge,h.1.1,h.1.2.1,h.1.2.2]
 split_ifs with h₁ h₂
 · rfl
 · exact absurd (ht h₁) h₂
 · rfl
def goodMain(p q r s:ℕ):List Channel→Bool
 | [a,b,c,d,e,f]=>checkedLane a 0 2 6 p 0 && checkedLane b 0 1 6 q r && checkedLane c 0 0 6 s 0 &&
   decide (3≤d.slope ∧ 3≤e.slope ∧ 3≤f.slope)
 | _=>false
def goodTail(p q r:ℕ):List Channel→Bool
 | [a,b,c,d,e,f]=>checkedLane a 0 0 4 p 0 && checkedLane b 3 0 10 0 q && checkedLane c 4 0 20 r 0 &&
   decide (8≤d.slope ∧ 8≤e.slope ∧ 8≤f.slope)
 | _=>false
theorem silence(c:Channel)(n m k:ℕ)(hm:m<k*n)(hk:k≤c.slope):c.calcAt n m=quiet:=by
 simp only[Channel.calcAt,if_neg (not_le_of_gt (hm.trans_le (Nat.mul_le_mul_right n hk)))]
def mainF(n m p q r s:ℕ):Note:=
 let a:=n +ₚ 1
 let b:=(a *ₚ (n +ₚ 2)) /ₚ 2
 let x:=m /ₚ 6 -ₚ 9
 let y:=m %ₚ 6
 (b *ₚ valF p y x +ₚ (a *ₚ valF q y x +ₚ valF s y x),a *ₚ valF r y x)
theorem mainF_eq(n m p q r s:ℕ)(cs:List Channel)(h:goodMain p q r s cs=true)
 (h0:54≤m)(h3:m<3*n):mainF n m p q r s=applyChannels n m cs:=by
 rcases cs with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,_|⟨g,t⟩⟩⟩⟩⟩⟩⟩<;>try contradiction
 simp only[goodMain,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨ha,hb⟩,hc⟩,hd,he,hf⟩:=h
 simp only[applyChannels,sealed _ _ _ _ _ _ n m ha (by omega),sealed _ _ _ _ _ _ n m hb (by omega),
  sealed _ _ _ _ _ _ n m hc (by omega),silence _ _ _ _ h3 hd,silence _ _ _ _ h3 he,silence _ _ _ _ h3 hf,
  zero_mul,Nat.zero_le,if_true,Nat.sub_zero,zeroV,chooseFast,amplify,blend,quiet,
  mul_zero,one_mul,add_zero,zero_add]
 rfl
def tailF(n m p q r:ℕ):Note:=
 let x:=m -ₚ 3 *ₚ n
 let y:=m -ₚ 4 *ₚ n
 (valF p (m %ₚ 4) (m /ₚ 4 -ₚ 9) +ₚ
   (bif Nat.ble (4 *ₚ n) m then valF r (y %ₚ 20) (y /ₚ 20 -ₚ 9) else 0),
  bif Nat.ble (3 *ₚ n) m then valF q (x %ₚ 10) (x /ₚ 10 -ₚ 9) else 0)
theorem tailF_eq(n m p q r:ℕ)(cs:List Channel)(h:goodTail p q r cs=true)
 (h0:36≤m)(h3:3*n≤m→90≤m-3*n)(h4:4*n≤m→180≤m-4*n)(h8:m<8*n):
 tailF n m p q r=applyChannels n m cs:=by
 rcases cs with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,_|⟨g,t⟩⟩⟩⟩⟩⟩⟩<;>try contradiction
 simp only[goodTail,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨ha,hb⟩,hc⟩,hd,he,hf⟩:=h
 simp only[applyChannels,sealed _ _ _ _ _ _ n m ha (by omega),sealed _ _ _ _ _ _ n m hb (by omega),
  sealed _ _ _ _ _ _ n m hc (by omega),silence _ _ _ _ h8 hd,silence _ _ _ _ h8 he,silence _ _ _ _ h8 hf,
  zero_mul,Nat.zero_le,if_true,Nat.sub_zero,zeroV,chooseFast,amplify,blend,quiet,
  mul_zero,one_mul,add_zero,zero_add]
 have hble(t:ℕ)(a z:ℕ):(bif Nat.ble t m then a else z)=(if t≤m then a else z):=by
  cases h:Nat.ble t m
  · rw[if_neg (fun ht=>Bool.false_ne_true (h.symm.trans (Nat.ble_eq.mpr ht)))]
    rfl
  · rw[if_pos (Nat.ble_eq.mp h)]
    rfl
 simp only[tailF,hble,show ∀ k t:ℕ,Nat.mul k t=k*t from fun _ _=>rfl,
   show ∀ k t:ℕ,Nat.add k t=k+t from fun _ _=>rfl]
 split_ifs<;>simp only[add_zero,zero_add]<;>rfl
private def mainW0_0:ℕ:=0x2d000002bf200001c99e0000319f200000000000000000b400000acf800006ec580000bd1c800000000000000002d000002a8a00001acca00002d01e00000000000000000b400000a758000067ae80000ab3d800000000000000002d0000029220000190e6000028afa00000000000000000b400000a1b8000060d3800009a8a80
private def mainW0_1:ℕ:=0xc800006a400002a1700000ebbe00000f61800000000005000002a8000010d6000005e4c00000627000000000001e00000ff0000065040000235c8000024ea000000000009600004fb00001f9140000b0ce80000b8920000000000208000114400006d6f0000264ee000027fd800000000002800001540000086b000002f260000031380
private def mainW0_2:ℕ:=0x7c880053cb4002a3e330012e8f8200195e754000000001f400014b04000a43210004853870005f7bd90000000007da00051cc00027e86800114a89c00167469c000000001f8600143070009b042400420ff18005461770000000007dc8004f4d4002574bb000fb55220013bdee4000000001f1800135100008fcaa0003b625d000497aa50
private def mainW0_3:ℕ:=0x12d800f93a8052639001b3abdb008ff479000982c842004b6003d536013f40c0067d97e4021c5eee00232384f8012d800f160804d4748018bc319007ea4b660081a66a4004b6003b5ce012b236005e3056c01da640a801ddbd810012d800e986804854e001665db3006ef0c24006ddf256004b600396660117ad8005525904019ea67500193bf768
private theorem mainGood0:goodMain mainW0_0 mainW0_1 mainW0_2 mainW0_3 mainLane0=true:=by decide+kernel
private def mainW1_0:ℕ:=0x2d000002bf200001c99e0000319f200000000000000000b400000acf800006ec580000bd1c800000000000000002d000002a8a00001acca00002d01e00000000000000000b400000a758000067ae80000ab3d800000000000000002d0000029220000190e6000028afa00000000000000000b400000a1b8000060d3800009a8a80
private def mainW1_1:ℕ:=0x7800003fc00001941000008d720000093a800000000002800001540000086b000002f2600000313800000000000a00000550000021ac00000bc9800000c4e000000000000a00000550000021ac00000bc9800000c4e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def mainW1_2:ℕ:=0x7c380052ecc00297d95001270abe001891d1c000000001f1800146e0000a0f7800046694b0005c562f0000000007c6000506e00026fae80010c7c440015a7c64000000001efa0013b91000968f5c003fcc3280051083d0000000007bc0004d850002462c4000f2ac9c0012f3324000000001ef000130ec0008cbd100039afe900046df430
private def mainW1_3:ℕ:=0x12d800f74b80511d1401a994b1008b856aa009254cd0004b6003cd7a013a3b7006567f24020b768d0021c4abc8012d800ef71804c0b1c01824c99007a9deaa007c830f0004b6003ae120126475005be650401cb0f76001ca7f618012d800e79780472304015d82b5006b4ba5600695f604004b60038eaa0112fab005301c540190cbb800182ef758
private theorem mainGood1:goodMain mainW1_0 mainW1_1 mainW1_2 mainW1_3 mainLane1=true:=by decide+kernel
private def mainW2_0:ℕ:=0x2d000002bf200001c99e0000319f200000000000000000b400000acf800006ec580000bd1c800000000000000002d000002a8a00001acca00002d01e00000000000000000b400000a758000067ae80000ab3d800000000000000002d0000029220000190e6000028afa00000000000000000b400000a1b8000060d3800009a8a80
private def mainW2_1:ℕ:=0x2800001540000086b000002f26000003138000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def mainW2_2:ℕ:=0x7be800520e40028bcf70011f85fa0017c52e4000000001ef000142bc0009dbcf000447f0f0005930850000000007bc0004f65000262f14001050c840014e770c000000001ef0001386c00093d050003e21af0004e4ef90000000007bc0004cd100023be3c000ec690400125073c000000001ef00012e1c0008a363000382c9b0004475190
private def mainW2_3:ℕ:=0x12d800f55c804fd968019fa979008732f62008caeb50004b6003c5be013541600630135c01fafcf1802071a460012d800ed82804ad1c0017900a30076b1eb800778cb5a004b6003a65601217680059a6bf401bc2290001b7ec7f8012d800e5a88045f3f80154d0d90067bf96e0065084ac004b600386ee010e5320050e815c018351ce80172b9ff0
private theorem mainGood2:goodMain mainW2_0 mainW2_1 mainW2_2 mainW2_3 mainLane2=true:=by decide+kernel
private def mainW3_0:ℕ:=0x2d000002bf200001c99e0000319f200000000000000000b400000acf800006ec580000bd1c800000000000000002d000002a8a00001acca00002d01e00000000000000000b400000a758000067ae80000ab3d800000000000000002d0000029220000190e6000028afa00000000000000000b400000a1b8000060d3800009a8a80
private def mainW3_1:ℕ:=0
private def mainW3_2:ℕ:=0x7bc00051450002804c400118305c0016fb9e4000000001ef00013fec0009b09100042c3f9000563c130000000007bc0004eb10002584ec000fe595c001433694000000001ef0001359c0009132f0003c82f50004ba2030000000007bc0004c1d0002319b4000e6256c0011adb54000000001ef00012b4c00087af500036a94d000420aef0
private def mainW3_3:ℕ:=0x12d800f36d804e988c0195ea330082fd1b800873a3c2004b6003be0201305290060a548c01eaf21b801f2a6ec0012d800eb9380499b34016fdf370072e0b900072c35e2004b60039e9a011cb0f005771a3c01ad9d58801a604db0012d800e3b98044c7bc014c481f00644c96c0060d9e4e004b60037f320109b6d004ed881c017638b8801631f130
private theorem mainGood3:goodMain mainW3_0 mainW3_1 mainW3_2 mainW3_3 mainLane3=true:=by decide+kernel
def queryMain(x m:ℕ):Note:=
 let n:=x/4
 if 54≤m∧m<3*n then
  match x%4 with
  | 0=>mainF n m mainW0_0 mainW0_1 mainW0_2 mainW0_3
  | 1=>mainF n m mainW1_0 mainW1_1 mainW1_2 mainW1_3
  | 2=>mainF n m mainW2_0 mainW2_1 mainW2_2 mainW2_3
  | 3=>mainF n m mainW3_0 mainW3_1 mainW3_2 mainW3_3
  | _=>quiet
 else evalMain x m
theorem queryMain_eq(x m:ℕ):queryMain x m=evalMain x m:=by
 unfold queryMain
 dsimp only
 split_ifs with h
 · rw[evalMain_eq,report]
   have hi:=Nat.mod_lt x (by decide:0<4)
   generalize x%4=i at *
   interval_cases i
   · exact mainF_eq _ _ _ _ _ _ _ mainGood0 h.1 h.2
   · exact mainF_eq _ _ _ _ _ _ _ mainGood1 h.1 h.2
   · exact mainF_eq _ _ _ _ _ _ _ mainGood2 h.1 h.2
   · exact mainF_eq _ _ _ _ _ _ _ mainGood3 h.1 h.2
 · rfl
private def tailW0_0:ℕ:=0x80000690000226a0000b44380003af2880003d9cf80002000019a0000832c00029ea78000d60cf8000da5ae8000800006400001f3600009baa000030765000030381000020000186000076ac000241008000af1c38000a9d508
private def tailW0_1:ℕ:=0x9c4007a602026557a00c01ba0603c2a255603c4a13a20271001e49e80964a9c02e9a8f700e73228900e55cbdf009c40077ef2024d1c800b4d5eee03780f7fa036821f460271001dada80904b7402bd79a300d51c49100cf27f9f009c400757e202355e600aa036060331e7d5e0312ded2c0271001d116808a6b8c0293122b00c41b7a500bab43fd809c400730d2021e1d4009fa19ce02effdc2202c46900c0271001c7528084aae4026a692f00b42474d00a7e66bd809c400709c202075920095ae4c602b2249e6027c562ce0271001bd8e807f097c0243754f00a52c2d10096a47798
private def tailW0_2:ℕ:=0xafc808919a82ac57e50d57dcb4a4299b6cf2427bcc7e62bf20221a780a9605a034932c0c1051abe0d1035737a90afc8087ba1829eb3b50cf23c4663ff8bd0aa3f3838e062bf2021c2940a5fbb303300bf580fabf49420f68bb3ba0afc80865a8829132ad0c8ea50923d6be25a63c15ca23c2bf20216ab00a29fd6031766cdc0f0b380d50ea42c2cb8afc8084faf8283d4cd0c2d11b6e3af2bf08639138151e2bf202112cc09f4cc302ff41f800e6f5c80a0de7873620afc80839b682769a150bcd7d09a388cec6ca3630649fe2bf2020bae809c027a02e79c22c0dd84865d0d328e88b8afc80823bd826982850b6fe1bb6363a04ed2336b7f5be2bf20206304098c0fb02d073fc80d45e27820c85059a38afc8080dc4825c8e1d0b143a86233f9a3fde30c3e1e3a2bf20200b20095884602b9c833c0cb811b650bdeb12260afc807f7cb824fbcdd0aba8223e31cb6620e2e38a193a2bf201fb33c092585b02a3977700c2ebd62a0b3f571738afc807e1d282430ec50a62b34ea2faee8e622bc8d8bbe2bf201f5b5808f313a028de074c0ba9cd02d0aa6bea9c8afc807cbd9823683d50a0cc8c062da3caeba2973a690e2bf201f037408c12e30278a1db80b29286020a14b042d0
private theorem tailGood0:goodTail tailW0_0 tailW0_1 tailW0_2 tailLane0=true:=by decide+kernel
private def tailW1_0:ℕ:=0x80000690000226a0000b44380003af2880003d9cf80002000019a0000832c00029ea78000d60cf8000da5ae8000800006400001f3600009baa000030765000030381000020000186000076ac000241008000af1c38000a9d508
private def tailW1_1:ℕ:=0x9c40079c3e025f3d200bd3f53a03af91f6603accfd0a0271001e22d8094c7e402de721100e29250d00dfa47bf009c4007752e024721400b216a3203661e3a203522a2060271001d869808ed08c02b2b59500d0c2c6500c9e28ff009c40074e1e022f82600a7607fa03210a2de02fea47260271001cea58088f8740288be9d00c00575100b5dac9f009c4007270e0218608009d1a91202e02877a02b1d114c0271001c4e180833f9c026083c900b04f24900a3724dd809c4006fffe0201bba0093427fa02a34cad6026b46d300271001bb1d807da6040239fbb900a194d8500928f5c18
private def tailW1_2:ℕ:=0xafc8088a4782a7c7ed0d35c229e41b71d86e41617f2ea2bf2021fd2c0a83dd30340c1f641019deba60ff047fd60afc808744e829a2f750cd0d00ca3f1ce46823e2914ab62bf2021a5480a4dc1a0327c68700f75d33e50f264f4518afc8085e55828cba250c6de55e63c96a7ada3b117977e2bf20214d640a1832b030f4c4ac0ed6b9e760e646a9038afc808485c827f67fd0c0cfcd923a23fffb63819b059e2bf2020f58009e330602f751f000e3c790050daa5b34b8afc8083263827238fd0bae1136e37c4870363540c13982bf20209d9c09aebab02dfd62540da6f71760cf7e3d038afc8081c6a82652d250b511d31a3577d785a3285b917e2bf202045b8097ad1a02c8d79900d161afe50c4cc84440afc8080671825844750af61b836333d8d5022fe7a9fc62bf201fedd4094775302b254f9c0c89cbca60ba8cdb2f8afc807f078824b7eed0a9d06e623115453ee2d65aaed22bf201f95f00914a56029c4cf600c01f0d450b0bba7be0afc807da7f823edc8d0a45da13e2efe9d3be2afed7dc42bf201f3e0c08e26230286be3c40b7e71b860a75563810afc807c48682325d5509f08fc6a2cf9343f228b2519e82bf201ee62808b0aba0271a77b00aff3656509e569b768
private theorem tailGood1:goodTail tailW1_0 tailW1_1 tailW1_2 tailLane1=true:=by decide+kernel
private def tailW2_0:ℕ:=0x80000690000226a0000b44380003af2880003d9cf80002000019a0000832c00029ea78000d60cf8000da5ae8000800006400001f3600009baa000030765000030381000020000186000076ac000241008000af1c38000a9d508
private def tailW2_1:ℕ:=0x9c4007927a02592a700ba6a3dc039cc8a24039572f7c0271001dfbc8093472002d357bb80de03dfe80da087d1809c40076b6a02412dd00af5e68c035471244033c9fe7c0271001d5f8808d579802a80d8180cc79f5780c4b7b4b009c4007445a0229ae300a4c48ac03106de9402ead0ff60271001cc3480878750027e867380bbff70880b11a403009c40071d4a0212ab9009a9a4bc02d091d34029f99af60271001c2708081d6480256b93180ac89279809f158b3809c4006f63a01fc25f0090dd53c0294b0b44025a91de60271001b8ac807c448002309c5b809e0c2d2808e901c10
private def tailW2_2:ℕ:=0xafc80882f482a33bdd0d13e1ec240d6c858e404af3e822bf2021dfe00a71c4603385fac40fe2a12650fac096710afc8086cfb8295af1d0caf9d89e3e434445e3d1d95c7c2bf202187fc0a3bd7b031f8f7380f403e9820ee4c91a38afc8085702828845850c4d5ed4a3bc39a0523a10b1fb82bf202130180a0677a03073ffd40ea2c595d0e2587c8b8afc8084109827aff150bed2086639576294a37234cffe2bf2020d83409d1a4302ef6ff800e0a1c80a0d6e073638afc8082b10826ddbcd0b8edd59236fe3800634547071e2bf20208050099d5d602d81e1240d7629fd50cbe0a6ca0afc80815178260dbad0b329006e34b7b562631a32b0002bf2020286c0969a3302c148fa80ce6d4f420c1555b8d0afc807ff1e8253feb50ad83349a328376e2a2f0e905f02bf201fd088093675a02aaef5f40c5c0490d0b73aea6e0afc807e925824744e50a7fc1db6306119b722c95b93902bf201f78a40903d4b02950fef00bd5a042a0ad8dbff50afc807d32c823aae3d0a29367622e503c23e2a37c32422bf201f20c008d1c06027fa95840b538fbc50a44a5c348afc807bd33822e3abd09d48bd3e2c507d7ae27f3d08fc2bf201ec8dc08a038b026aba4980ad5baf4209b6d52950
private theorem tailGood2:goodTail tailW2_0 tailW2_1 tailW2_2 tailLane2=true:=by decide+kernel
private def tailW3_0:ℕ:=0x80000690000226a0000b44380003af2880003d9cf80002000019a0000832c00029ea78000d60cf8000da5ae8000800006400001f3600009baa000030765000030381000020000186000076ac000241008000af1c38000a9d508
private def tailW3_1:ℕ:=0x9c400788b602531f900b79c844038a49434037e91efc0271001dd4b8091c85002c85a8c80d9878e880d48a881809c400761a6023b42300acad65403430b19403278a3fc0271001d387808be098029d81fe80c8428b780bfa91c9809c40073a960223e1d00a22fa74030015d4402d76b27c0271001c9c38086182002746a4480b80a1de80ac74453009c40071386020cfe7009820f2402c13c924028dc93760271001bfff80806ee8024d09fe80a8d32b5809ad1b4c009c4006ec7601f6981008e7eee4028653614024a3d7060271001b63b807ae4f0022757cc809a92d54808aa83768
private def tailW3_2:ℕ:=0xafc8087ba1829eb3b50cf23c4663ff8bd0aa3f3838e062bf2021c2940a5fbb303300bf580fabf49420f68bb3ba0afc80865a8829132ad0c8ea50923d6be25a63c15ca23c2bf20216ab00a29fd6031766cdc0f0b380d50ea42c2cb8afc8084faf8283d4cd0c2d11b6e3af2bf08639138151e2bf202112cc09f4cc302ff41f800e6f5c80a0de7873620afc80839b682769a150bcd7d09a388cec6ca3630649fe2bf2020bae809c027a02e79c22c0dd84865d0d328e88b8afc80823bd826982850b6fe1bb6363a04ed2336b7f5be2bf20206304098c0fb02d073fc80d45e27820c85059a38afc8080dc4825c8e1d0b143a86233f9a3fde30c3e1e3a2bf20200b20095884602b9c833c0cb811b650bdeb12260afc807f7cb824fbcdd0aba8223e31cb6620e2e38a193a2bf201fb33c092585b02a3977700c2ebd62a0b3f571738afc807e1d282430ec50a62b34ea2faee8e622bc8d8bbe2bf201f5b5808f313a028de074c0ba9cd02d0aa6bea9c8afc807cbd9823683d50a0cc8c062da3caeba2973a690e2bf201f037408c12e30278a1db80b29286020a14b042d0afc807b5e0822a1c0d09b8bd3322ba9abdd627382f2062bf201eab90088fd560263da59c0aacb78750988f57f08
private theorem tailGood3:goodTail tailW3_0 tailW3_1 tailW3_2 tailLane3=true:=by decide+kernel
private def tailW4_0:ℕ:=0x80000690000226a0000b44380003af2880003d9cf80002000019a0000832c00029ea78000d60cf8000da5ae8000800006400001f3600009baa000030765000030381000020000186000076ac000241008000af1c38000a9d508
private def tailW4_1:ℕ:=0x9c40077ef2024d1c800b4d5eee03780f7fa036821f460271001dada80904b7402bd79a300d51c49100cf27f9f009c400757e202355e600aa036060331e7d5e0312ded2c0271001d116808a6b8c0293122b00c41b7a500bab43fd809c400730d2021e1d4009fa19ce02effdc2202c46900c0271001c7528084aae4026a692f00b42474d00a7e66bd809c400709c202075920095ae4c602b2249e6027c562ce0271001bd8e807f097c0243754f00a52c2d10096a4779809c4006e2b201f1120008c2716e027830b4a023a407040271001b3ca80798754021e2d2b009727d390086d57498
private def tailW4_2:ℕ:=0xafc808744e829a2f750cd0d00ca3f1ce46823e2914ab62bf2021a5480a4dc1a0327c68700f75d33e50f264f4518afc8085e55828cba250c6de55e63c96a7ada3b117977e2bf20214d640a1832b030f4c4ac0ed6b9e760e646a9038afc808485c827f67fd0c0cfcd923a23fffb63819b059e2bf2020f58009e330602f751f000e3c790050daa5b34b8afc8083263827238fd0bae1136e37c4870363540c13982bf20209d9c09aebab02dfd62540da6f71760cf7e3d038afc8081c6a82652d250b511d31a3577d785a3285b917e2bf202045b8097ad1a02c8d79900d161afe50c4cc84440afc8080671825844750af61b836333d8d5022fe7a9fc62bf201fedd4094775302b254f9c0c89cbca60ba8cdb2f8afc807f078824b7eed0a9d06e623115453ee2d65aaed22bf201f95f00914a56029c4cf600c01f0d450b0bba7be0afc807da7f823edc8d0a45da13e2efe9d3be2afed7dc42bf201f3e0c08e26230286be3c40b7e71b860a75563810afc807c48682325d5509f08fc6a2cf9343f228b2519e82bf201ee62808b0aba0271a77b00aff3656509e569b768afc807ae8d82260145099d22b862b04aa4ea267f3dda62bf201e8e44087f81b025d0760c0a8426d16095bbefcd0
private theorem tailGood4:goodTail tailW4_0 tailW4_1 tailW4_2 tailLane4=true:=by decide+kernel
private def tailW5_0:ℕ:=0x80000690000226a0000b44380003af2880003d9cf80002000019a0000832c00029ea78000d60cf8000da5ae8000800006400001f3600009baa000030765000030381000020000186000076ac000241008000af1c38000a9d508
private def tailW5_1:ℕ:=0x9c4007752e024721400b216a3203661e3a203522a2060271001d869808ed08c02b2b59500d0c2c6500c9e28ff009c40074e1e022f82600a7607fa03210a2de02fea47260271001cea58088f8740288be9d00c00575100b5dac9f009c4007270e0218608009d1a91202e02877a02b1d114c0271001c4e180833f9c026083c900b04f24900a3724dd809c4006fffe0201bba0093427fa02a34cad6026b46d300271001bb1d807da6040239fbb900a194d8500928f5c1809c4006d8ee01eb93c0089d5f32026a4b552022aa0dda0271001b15980782bac02151d0d0093cbcfd0083194b18
private def tailW5_2:ℕ:=0xafc8086cfb8295af1d0caf9d89e3e434445e3d1d95c7c2bf202187fc0a3bd7b031f8f7380f403e9820ee4c91a38afc8085702828845850c4d5ed4a3bc39a0523a10b1fb82bf202130180a0677a03073ffd40ea2c595d0e2587c8b8afc8084109827aff150bed2086639576294a37234cffe2bf2020d83409d1a4302ef6ff800e0a1c80a0d6e073638afc8082b10826ddbcd0b8edd59236fe3800634547071e2bf20208050099d5d602d81e1240d7629fd50cbe0a6ca0afc80815178260dbad0b329006e34b7b562631a32b0002bf2020286c0969a3302c148fa80ce6d4f420c1555b8d0afc807ff1e8253feb50ad83349a328376e2a2f0e905f02bf201fd088093675a02aaef5f40c5c0490d0b73aea6e0afc807e925824744e50a7fc1db6306119b722c95b93902bf201f78a40903d4b02950fef00bd5a042a0ad8dbff50afc807d32c823aae3d0a29367622e503c23e2a37c32422bf201f20c008d1c06027fa95840b538fbc50a44a5c348afc807bd33822e3abd09d48bd3e2c507d7ae27f3d08fc2bf201ec8dc08a038b026aba4980ad5baf4209b6d52950afc807a73a8221ea650981bcaea2a617e1c225c908bd02bf201e70f8086f3da0256417140a5c0a23d092f349a08
private theorem tailGood5:goodTail tailW5_0 tailW5_1 tailW5_2 tailLane5=true:=by decide+kernel
def queryTail(x m:ℕ):Note:=
 let n:=x/6
 if 36≤m∧(3*n≤m→90≤m-3*n)∧(4*n≤m→180≤m-4*n)∧m<8*n then
  match x%6 with
  | 0=>tailF n m tailW0_0 tailW0_1 tailW0_2
  | 1=>tailF n m tailW1_0 tailW1_1 tailW1_2
  | 2=>tailF n m tailW2_0 tailW2_1 tailW2_2
  | 3=>tailF n m tailW3_0 tailW3_1 tailW3_2
  | 4=>tailF n m tailW4_0 tailW4_1 tailW4_2
  | 5=>tailF n m tailW5_0 tailW5_1 tailW5_2
  | _=>quiet
 else evalTail x m
theorem queryTail_eq(x m:ℕ):queryTail x m=evalTail x m:=by
 unfold queryTail
 dsimp only
 split_ifs with h
 · rw[evalTail_eq,report]
   have hi:=Nat.mod_lt x (by decide:0<6)
   generalize x%6=i at *
   interval_cases i
   · exact tailF_eq _ _ _ _ _ _ tailGood0 h.1 h.2.1 h.2.2.1 h.2.2.2
   · exact tailF_eq _ _ _ _ _ _ tailGood1 h.1 h.2.1 h.2.2.1 h.2.2.2
   · exact tailF_eq _ _ _ _ _ _ tailGood2 h.1 h.2.1 h.2.2.1 h.2.2.2
   · exact tailF_eq _ _ _ _ _ _ tailGood3 h.1 h.2.1 h.2.2.1 h.2.2.2
   · exact tailF_eq _ _ _ _ _ _ tailGood4 h.1 h.2.1 h.2.2.1 h.2.2.2
   · exact tailF_eq _ _ _ _ _ _ tailGood5 h.1 h.2.1 h.2.2.1 h.2.2.2
 · rfl
def fastCost4(a w m:ℕ):ℕ:=
 atom m fun m=>atom a fun a=>atom w fun w=>
 let t:=queryMain m w
 let u:=queryTail w (w +ₚ m -ₚ a)
 (t.1 +ₚ u.2) -ₚ (t.2 +ₚ u.1)
theorem fastCost4_eq(a w m:ℕ):fastCost4 a w m=costFast a w m:=by
 change (queryMain m w).1 +ₚ (queryTail w (w+m-a)).2 -ₚ
  ((queryMain m w).2 +ₚ (queryTail w (w+m-a)).1)=_
 rw[queryMain_eq,queryTail_eq]
 rfl
end Aster71.Biv.TicketCost18
namespace Aster71.Bevel
open Biv Biv.TicketCost18
namespace Flat
local infixl:65 " +ₚ " => Nat.add
local infixl:65 " -ₚ " => Nat.sub
local infixl:70 " *ₚ " => Nat.mul
local infixl:70 " /ₚ " => Nat.div
def scoreF(a b d e f n:ℕ):ℕ:=
 atom n fun n=>
 let s:=n *ₚ (n -ₚ 1)
 let p:=s *ₚ (2 *ₚ n -ₚ 1)
 let g:=15 *ₚ s *ₚ s
 60 *ₚ n *ₚ a *ₚ d +ₚ 30 *ₚ s *ₚ b *ₚ d +ₚ 10 *ₚ p *ₚ (a *ₚ f +ₚ 4 *ₚ d) +ₚ
  g *ₚ b *ₚ f +ₚ 2 *ₚ p *ₚ (3 *ₚ s -ₚ 1) *ₚ 4 *ₚ f -ₚ e *ₚ
   (30 *ₚ s *ₚ a +ₚ 10 *ₚ p *ₚ b +ₚ g *ₚ 4)
def rowF(n v f a b x r:ℕ):ℕ:=
 let t:=x -ₚ v *ₚ r
 let q:=t /ₚ 4
 let d:=t -ₚ 2 *ₚ q
 scoreF a b ((q +ₚ 1) *ₚ d) (v *ₚ (d +ₚ 2 *ₚ (q +ₚ 1))) f
   (min ((n +ₚ 3 -ₚ r) /ₚ 4) (q /ₚ v +ₚ 1))
def spanF(n v f x:ℕ):ℕ:=
 atom x fun x=>
 (rowF n v f 1 4 x 0 +ₚ rowF n v f 4 8 x 2 +ₚ
  (rowF n v f 2 6 x 1 +ₚ rowF n v f 6 10 x 3)) /ₚ 60
def lineF(a w y m:ℕ):ℕ:=
 atom y fun y=>
 spanF y 2 8 (m +ₚ w +ₚ y -ₚ (a +ₚ 1)) -ₚ spanF y 1 2 (m +ₚ w -ₚ (a +ₚ 1))
theorem lineF_eq(a w y m:ℕ):lineF a w y m=fastLine a w y m:=rfl
def speedBulk(b u a w m j δ:ℕ):=
 decide (w≤a∧w-u≤a-b∧fastCost4 a w m≤δ+fastCost4 (a-b) (w-u) (m-j))
def speedStep(b u a w y v m j δ:ℕ):=
 let out:=lineF (a-b) (w-u) v (m-j)
 let income:=lineF a w y m+δ
 decide (out≤ income) && speedBulk b u a w m j (income-out)
def speedOrder(b u a w y l t j δ:ℕ):=
 let z:=localTrim b u a w y t
 let v:=z+l-(b+u)
 decide (b+u≤l+z∧easy a w z t∧easy (a-b) (w-u) v (t-j)) &&
  speedStep b u a w z v t j δ
def speedMeter(b u a w y l m e δ:ℕ):=
 decide (b≤a∧u≤w∧l≤a+w-y) && hotTest (a-b) (w-u) m &&
 check (fun j=>speedOrder b u a w y l (m-e*j) j δ) (b+u+1)
theorem speedMeter_eq(b u a w y l m e δ:ℕ):speedMeter b u a w y l m e δ=meter b u a w y l m e δ:=by
 simp only[speedMeter,speedOrder,speedStep,speedBulk,fastCost4_eq,lineF_eq,meter,testOrder,step,bulkTest]<;>rfl
end Flat
def directBulk(b u a w m j δ:ℕ):=
 decide (w≤a∧w-u≤a-b∧w≤2*w+1∧w-u≤2*(w-u)+1∧w-u≤w-u∧
   fastCost4 a w m≤δ+fastCost4 (a-b) (w-u) (m-j))
theorem directBulk_eq(b u a w m j δ:ℕ):directBulk b u a w m j δ=bulkTest b u a w w w u u m j δ:=by
 simp only[directBulk,bulkTest,if_pos (le_refl w),fastCost4_eq]
def speedMeter(b u a w L₀ L₁ m e δ:ℕ):=
 if L₀<a+w then Flat.speedMeter b u a w (a+w-L₀) L₁ m e δ
 else
  decide (b≤a∧u≤w∧u≤w∧u≤w∧L₁≤L₀) &&
  hotTest (a-b) (w-u) (w-u) (w-u) m &&
  (decide (a-b+(w-u)≤L₀-L₁) &&
   Tests.check (fun j=>directBulk b u a w (m-e*j) j δ) (b+u+1))
theorem speedMeter_eq(b u a w L₀ L₁ m e δ:ℕ):
 speedMeter b u a w L₀ L₁ m e δ=ticketMeter b u a w w w L₀ u u L₁ m e δ:=by
 simp only[speedMeter,ticketMeter,and_true,Flat.speedMeter_eq,directBulk_eq]
 split_ifs with h
 · rfl
 rw[meterTestB,if_pos (le_of_not_gt h)]
def speedCheck (b u a w l d c g₀ g₁ i:ℕ) (x:Ticket):=
 let L₀:=a+w-x.trim
 let L₁:=b+g₁
 let m:=x.depth
 let e:=x.scale
 let j:=x.top
 let δ:=x.charge
 decide (a≤l∧a≤L₀∧a-b≤L₀-L₁∧(g₀=g₁∨a-b+(w-u)≤L₀-L₁)) &&
 ready a w w w L₀ && ready (a-b) (w-u) (w-u) (w-u) (L₀-L₁) &&
 decide (d≤e∧(i=131071*b∨132023*b≤ i)∧max i (132023*b)≤j ∧
  e*(j+178295-131071)+j+131071*(a-b)≤m*178295) &&
  cornerB b u a w w w L₀ u u L₁ l m e δ c i 0 && cornerB b u a w w w L₀ u u L₁ l m e δ c (max i (132023*b)) 952 &&
  cornerB b u a w w w L₀ u u L₁ l m e δ c j 0 && cornerB b u a w w w L₀ u u L₁ l m e δ c j 952 &&
  speedMeter b u a w L₀ L₁ m e δ
theorem speedCheck_eq(b u a w l d c g₀ g₁ i:ℕ)(x:Ticket):
 speedCheck b u a w l d c g₀ g₁ i x=x.check b u a w w w u u l d c g₀ g₁ i:=by
 simp only[speedCheck,Ticket.check,speedMeter_eq]
def speedPack (b u a w l d c g₀ g₁ j:ℕ):ℕ→List Ticket→Bool
 | i,[]=>decide (j≤ i)
 | i,x::xs=>speedCheck b u a w l d c g₀ g₁ i x &&
   speedPack b u a w l d c g₀ g₁ j (x.top+1) xs
theorem speedPack_eq(b u a w l d c g₀ g₁ j i:ℕ)(xs:List Ticket):
 speedPack b u a w l d c g₀ g₁ j i xs=pack b u a w w w u u l d c g₀ g₁ j i xs:=by
 induction xs generalizing i with
 | nil=>rfl
 | cons x xs ih=>rw[speedPack,pack,speedCheck_eq,ih]
theorem agreeF {b u a w l d c g₀ g₁ i j:ℕ} {xs:List Ticket}
 (hx:speedPack b u a w l d c g₀ g₁ j i xs=true):
 Coverage b u a w w w u u l d c i j g₀ g₁:=by
 rw[speedPack_eq] at hx
 exact agree hx
end Aster71.Bevel
end
end TicketCost18
