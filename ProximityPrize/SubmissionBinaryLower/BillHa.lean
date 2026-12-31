import ProximityPrize.SubmissionBinaryLower.P6Global74
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 28000
set_option maxHeartbeats 8000000
namespace ProximityPrize.SubmissionBinaryLower.ubP.Trace75
open Int.Internal.Linear
open Lean (RArray)
set_option maxRecDepth 64000
set_option maxHeartbeats 400000000
private abbrev l {α:Type} := @RArray.leaf α
private abbrev b {α:Type} := @RArray.branch α
private abbrev a:=Expr.add
private abbrev k:=Expr.num
private abbrev m:=Expr.mulL
private abbrev v:=Expr.var
private def packedWidth (lenBits:Nat):Nat->Nat->Nat
 | 0,_=>0
 | n+1,lengths =>
  lengths%(1 <<< lenBits) + packedWidth lenBits n (lengths >>> lenBits)
private def packedTree (read:Nat->Nat->Nat) (lenBits:Nat) :
    Nat->Nat->Nat->Nat->Nat->DB
  | 0,start,_,lengths,data =>
    l (read start (data%(1 <<< (lengths%(1 <<< lenBits)))))
  | depth+1,start,width,lengths,data =>
    if width<=1 then
      l (read start (data%(1 <<< (lengths%(1 <<< lenBits)))))
    else
      let left:=width/2
      let right:=start+left
      b right (packedTree read lenBits depth start left lengths data)
        (packedTree read lenBits depth right (width-left) (lengths >>> (lenBits*left))
          (data >>> packedWidth lenBits left lengths))
private def packedRow (read:Nat->Nat->Nat) (start width lenBits lengths data:Nat):DB :=
 packedTree read lenBits 6 start width lengths data
private def expandDigits (fromBits toBits n d:Nat):Nat :=
 Nat.rec (motive:=fun _=>ℕ→ℕ) (fun _=>0) (fun _ ih d=>Nat.add (Nat.mod d (Nat.shiftLeft 1 fromBits)) (Nat.shiftLeft (ih (Nat.shiftRight d fromBits)) toBits)) n d
private def orderedLit (pivot index:Nat):Nat :=
 Bool.rec (motive:=fun _=>ℕ) (Nat.mul 2 (Nat.sub index pivot)) (Nat.add (Nat.mul 2 (Nat.sub (Nat.sub pivot index) 1)) 1) (Nat.blt index pivot)
private def expandGaps (pivot digits n c d:Nat):Nat :=
 Nat.rec (motive:=fun _=>ℕ→ℕ→ℕ) (fun _ _=>0) (fun _ ih c d=>Nat.add (orderedLit pivot c) (Nat.shiftLeft (ih (Nat.add c (Nat.mod d (Nat.shiftLeft 1 digits))) (Nat.shiftRight d digits)) 10)) n c d
private def lg2 (n:Nat):Nat :=
 Nat.rec (motive:=fun _=>ℕ→ℕ→ℕ) (fun _ r=>r) (fun i ih n r=>Bool.rec (motive:=fun _=>ℕ) (ih (Nat.shiftRight n (Nat.pow 2 i)) (Nat.add r (Nat.pow 2 i))) (ih n r) (Nat.beq (Nat.shiftRight n (Nat.pow 2 i)) 0)) 11 n 0
private def readClause (width countWidth:Nat) (_ data:Nat):Nat :=
 let count:=data % (1 <<< countWidth)
 let record:=data >>> countWidth
 let contents :=
  if record % 2=0 then
   let code:=record >>> 1
   expandDigits (lg2 code/count) 10 count code
  else
   let gapWidth:=(record >>> 1) % 16
   let code:=record >>> 5
   expandGaps (1 <<< (width-1)) gapWidth count (code % (1 <<< width)) (code >>> width)
 count + (contents <<< 8)
private def readWeight (_width countWidth theoryCount index data:Nat):Nat :=
 if index < theoryCount then data
 else
  let count:=data % (1 <<< countWidth)
  let code:=data >>> countWidth
  count + (expandDigits (lg2 code/count) 16 count code <<< 12)
private abbrev M0 (coeff:Int) (j:Nat):=m coeff (v j)
private abbrev M (coeff:Int) (j:Nat) (tail:Expr):=a (M0 coeff j) tail
private abbrev V (j:Nat) (tail:Expr):=a (v j) tail
private abbrev C (coeff:Int) (tail:Expr):=a (k coeff) tail
private abbrev G (j:Nat):=M0 (-1) j
private abbrev N (j:Nat) (tail:Expr):=a (G j) tail
private abbrev T (j:Nat) (tail:Expr):=M 2 j tail
namespace Bill80xuDghha0
private def atoms:At:=(b 85 (b 42 (b 21 (b 10 (b 5 (b 2 (b 1 (l (v 26)) (l (C 1 (M0 (-1) 26)))) (b 3 (l (v 31)) (b 4 (l (V 26 (M0 (-1) 31))) (l (v 6))))) (b 7 (b 6 (l (v 0)) (l (M (-1) 0 (V 26 (M0 (-1) 31))))) (b 8 (l (v 5)) (b 9 (l (V 30 (v 31))) (l (M (-1) 5 (M (-1) 30 (M 2 40 (v 45))))))))) (b 15 (b 12 (b 11 (l (V 5 (V 30 (M (-2) 40 (M0 (-1) 45))))) (l (V 5 (M (-2) 8 (V 26 (M (-1) 31 (M0 (-1) 34))))))) (b 13 (l (C 1 (M (-1) 5 (M 2 8 (M (-1) 26 (V 31 (v 34))))))) (b 14 (l (v 34)) (l (M 4 28 (M (-1) 34 (M0 2 40))))))) (b 18 (b 16 (l (C 1 (M (-2) 9 (v 34)))) (b 17 (l (M 2 9 (M0 (-1) 34))) (l (M (-2) 9 (M 2 31 (v 32)))))) (b 19 (l (v 45)) (b 20 (l (v 27)) (l (C 1 (M0 (-1) 27)))))))) (b 31 (b 26 (b 23 (b 22 (l (v 48)) (l (M 2 7 (V 27 (M0 (-1) 40))))) (b 24 (l (M (-2) 7 (M (-1) 27 (v 40)))) (b 25 (l (M (-1) 1 (V 7 (M0 2 29)))) (l (V 26 (M (-4) 31 (M (-4) 34 (v 38)))))))) (b 28 (b 27 (l (M (-1) 5 (V 30 (M (-2) 31 (M (-2) 34 (v 38)))))) (l (M (-1) 5 (M (-3) 31 (v 39))))) (b 29 (l (M (-1) 38 (v 39))) (b 30 (l (C 1 (M 4 3 (v 39)))) (l (v 28)))))) (b 36 (b 33 (b 32 (l (M (-2) 10 (v 33))) (l (M 2 10 (V 27 (M0 (-1) 33))))) (b 34 (l (M (-2) 10 (M (-1) 27 (v 33)))) (b 35 (l (V 3 (M 3 31 (v 32)))) (l (C 1 (M 4 2 (M (-1) 26 (v 39)))))))) (b 39 (b 37 (l (V 5 (V 9 (V 26 (M (-2) 28 (M (-1) 31 (V 35 (M0 (-1) 40)))))))) (b 38 (l (C 1 (M (-2) 11 (v 35)))) (l (M 2 11 (M0 (-1) 35))))) (b 40 (l (V 1 (V 2 (V 5 (V 11 (M (-1) 28 (M0 (-1) 40))))))) (b 41 (l (v 46)) (l (M 4 0 (M (-4) 2 (M (-2) 5 (V 32 (M0 (-2) 44)))))))))))) (b 63 (b 52 (b 47 (b 44 (b 43 (l (M (-4) 0 (M 4 2 (M 2 5 (M (-1) 32 (M0 2 44)))))) (l (M (-4) 2 (M (-2) 4 (M (-2) 5 (M 2 28 (M (-1) 33 (v 40)))))))) (b 45 (l (M 4 2 (M 2 4 (M 2 5 (M (-2) 28 (V 33 (M0 (-1) 40))))))) (b 46 (l (M 2 2 (M (-1) 3 (V 5 (M (-2) 28 (M (-1) 40 (v 42))))))) (l (M (-1) 2 (M (-1) 5 (V 28 (V 40 (V 46 (M0 (-1) 47)))))))))) (b 49 (b 48 (l (V 2 (V 5 (M (-1) 28 (M (-1) 40 (M (-1) 46 (v 47))))))) (l (M (-2) 12 (v 40)))) (b 50 (l (C 1 (M 2 12 (M0 (-1) 40)))) (b 51 (l (V 26 (V 40 (M0 2 46)))) (l (C 1 (V 5 (M (-2) 13 (M 3 26 (M0 (-3) 31)))))))))) (b 57 (b 54 (b 53 (l (M (-1) 5 (M 2 13 (M (-3) 26 (M0 3 31))))) (l (V 13 (M0 (-1) 36)))) (b 55 (l (C 1 (M (-1) 5 (M (-1) 36 (v 37))))) (b 56 (l (V 28 (M0 (-1) 29))) (l (V 27 (M0 (-1) 45)))))) (b 60 (b 58 (l (M (-1) 27 (v 45))) (b 59 (l (M (-1) 33 (M (-1) 40 (M0 2 41)))) (l (M (-1) 46 (v 48))))) (b 61 (l (V 46 (M0 (-1) 48))) (b 62 (l (V 5 (M0 (-2) 14))) (l (M 2 5 (M (-2) 6 (M 6 7 (M 2 14 (M 50 31 (M 15 32 (M 2 40 (M0 (-20) 41)))))))))))))) (b 74 (b 68 (b 65 (b 64 (l (M (-2) 15 (V 28 (M0 (-1) 46)))) (l (M 2 15 (M (-1) 28 (v 46))))) (b 66 (l (M (-2) 16 (v 44))) (b 67 (l (M 2 16 (M0 (-1) 44))) (l (V 4 (M0 (-2) 17)))))) (b 71 (b 69 (l (M (-1) 4 (M0 2 17))) (b 70 (l (M (-2) 18 (v 42))) (l (M 2 18 (M0 (-1) 42))))) (b 72 (l (V 2 (M (-1) 3 (M0 (-4) 20)))) (b 73 (l (M (-1) 2 (V 3 (M0 4 20)))) (l (C 3 (M 4 21 (M (-1) 28 (v 46))))))))) (b 79 (b 76 (b 75 (l (M (-4) 21 (v 43))) (l (C 1 (M (-1) 16 (M0 2 22))))) (b 77 (l (V 15 (M0 (-2) 23))) (b 78 (l (C 1 (M (-1) 15 (M0 2 23)))) (l (V 17 (M0 (-2) 24)))))) (b 82 (b 80 (l (C 1 (M (-1) 17 (M0 2 24)))) (b 81 (l (M 2 16 (M (-4) 22 (M (-1) 28 (V 43 (M (-1) 44 (V 46 (v 47)))))))) (l (M (-1) 4 (M 2 17 (M (-4) 24 (M (-1) 28 (V 43 (V 46 (v 47)))))))))) (b 83 (l (C 1 (M (-1) 19 (M0 2 25)))) (b 84 (l (M 2 19 (M (-4) 25 (M (-1) 28 (V 43 (v 46)))))) (l (C (-1) (M 2 7 (M (-4) 31 (M (-1) 32 (V 33 (M (-1) 40 (M (-2) 43 (M0 (-4) 46)))))))))))))))) (b 128 (b 106 (b 95 (b 90 (b 87 (b 86 (l (V 5 (M (-1) 30 (M 2 31 (M 2 34 (M0 (-1) 38)))))) (l (M (-1) 26 (M 4 31 (M 4 34 (M0 (-1) 38)))))) (b 88 (l (V 5 (M 3 31 (M0 (-1) 39)))) (b 89 (l (V 38 (M0 (-1) 39))) (l (M (-1) 5 (M (-1) 9 (M (-1) 26 (M 2 28 (V 31 (M (-1) 35 (v 40))))))))))) (b 92 (b 91 (l (M0 (-1) 35)) (l (M0 (-1) 28))) (b 93 (l (M0 (-1) 46)) (b 94 (l (v 4)) (l (V 4 (M0 (-1) 44))))))) (b 100 (b 97 (b 96 (l (V 4 (M0 (-1) 42))) (l (V 4 (M0 (-1) 47)))) (b 98 (l (M (-1) 9 (M (-2) 26 (V 31 (v 36))))) (b 99 (l (M (-1) 13 (v 36))) (l (C (-1) (V 5 (V 36 (M0 (-1) 37)))))))) (b 103 (b 101 (l (M0 (-1) 37)) (b 102 (l (M0 (-1) 41)) (l (V 33 (V 40 (M0 (-2) 41)))))) (b 104 (l (v 43)) (b 105 (l (C (-1) (M0 (-1) 21))) (l (C (-2) (v 46)))))))) (b 117 (b 111 (b 108 (b 107 (l (v 15)) (l (C (-1) (M0 (-1) 23)))) (b 109 (l (C (-1) (v 27))) (b 110 (l (v 40)) (l (C 1 (M 3 21 (v 46))))))) (b 114 (b 112 (l (C (-1) (v 31))) (b 113 (l (M 3 3 (M (-1) 31 (v 39)))) (l (C (-1) (v 5))))) (b 115 (l (C 2 (M0 (-1) 32))) (b 116 (l (C (-3) (V 0 (M (-1) 2 (M (-1) 5 (V 16 (V 32 (M0 (-1) 44)))))))) (l (C (-3) (v 10))))))) (b 122 (b 119 (b 118 (l (C (-1) (v 34))) (l (v 8))) (b 120 (l (C (-1) (v 7))) (b 121 (l (C (-1) (V 10 (M 2 28 (M 4 31 (V 32 (M 2 40 (M (-2) 41 (M (-1) 43 (M0 (-2) 46)))))))))) (l (C (-1) (v 13)))))) (b 125 (b 123 (l (M0 (-1) 32)) (b 124 (l (C (-1) (M (-1) 0 (V 2 (V 5 (v 16)))))) (l (v 2)))) (b 126 (l (C (-1) (V 5 (v 22)))) (b 127 (l (C (-2) (M (-2) 0 (M 2 2 (V 5 (M (-1) 7 (M (-1) 26 (M 2 31 (V 33 (V 40 (M (-2) 41 (v 44)))))))))))) (l (C (-2) (M0 (-1) 17))))))))) (b 149 (b 138 (b 133 (b 130 (b 129 (l (M (-3) 0 (M 3 2 (V 5 (M 2 7 (V 13 (V 16 (M (-2) 26 (M 4 31 (M (-1) 41 (v 44))))))))))) (l (C (-6) (v 32)))) (b 131 (l (C 3 (M 3 0 (M (-3) 2 (M (-1) 5 (M (-1) 16 (M0 (-1) 44))))))) (b 132 (l (C 1 (V 2 (V 4 (V 5 (M 2 7 (V 13 (M (-1) 17 (M (-2) 26 (V 28 (M0 3 31))))))))))) (l (C (-2) (M (-1) 0 (V 2 (V 5 (M (-1) 16 (v 44)))))))))) (b 135 (b 134 (l (V 5 (M (-1) 13 (M (-1) 14 (V 26 (M0 (-1) 31)))))) (l (M (-1) 21 (M (-1) 23 (V 43 (v 46)))))) (b 136 (l (M 2 0 (V 4 (M (-1) 7 (M (-1) 28 (M 2 31 (V 32 (V 43 (M (-1) 44 (M0 2 46)))))))))) (b 137 (l (C (-2) (M 2 0 (M (-2) 2 (M (-1) 5 (V 32 (M0 (-1) 44))))))) (l (C (-4) (v 32))))))) (b 143 (b 140 (b 139 (l (C (-1) (v 9))) (l (C (-1) (V 15 (V 23 (v 46)))))) (b 141 (l (M (-1) 23 (v 43))) (b 142 (l (V 21 (v 48))) (l (V 23 (M (-1) 28 (v 46))))))) (b 146 (b 144 (l (C (-2) (v 28))) (b 145 (l (M (-1) 8 (V 27 (v 40)))) (l (C (-1) (M (-1) 14 (V 31 (v 40))))))) (b 147 (l (C (-2) (M (-1) 0 (M (-1) 4 (M 2 7 (V 16 (V 17 (M (-2) 22 (v 24))))))))) (b 148 (l (C (-1) (V 19 (M (-3) 21 (M (-2) 25 (v 43)))))) (l (C (-2) (M 2 19 (M (-2) 21 (M (-4) 25 (v 43))))))))))) (b 160 (b 154 (b 151 (b 150 (l (M 2 3 (V 30 (M (-1) 31 (M (-1) 34 (V 38 (M0 (-1) 40))))))) (l (C (-1) (M 2 0 (M (-2) 2 (M 2 3 (M (-2) 5 (V 32 (M (-1) 34 (V 39 (V 40 (M (-1) 44 (v 45))))))))))))) (b 152 (l (M (-1) 7 (M (-1) 27 (v 40)))) (b 153 (l (V 21 (v 46))) (l (C 1 (M 4 3 (V 20 (M (-1) 26 (v 39))))))))) (b 157 (b 155 (l (M (-2) 21 (V 43 (v 46)))) (b 156 (l (M (-2) 15 (M (-1) 21 (V 23 (V 28 (V 43 (v 46))))))) (l (M 2 15 (V 21 (M (-1) 23 (M (-1) 28 (v 46)))))))) (b 158 (l (v 24)) (b 159 (l (C 1 (V 2 (V 4 (M (-1) 7 (V 8 (M (-2) 9 (M (-1) 26 (M (-1) 28 (M 3 31 (V 32 (v 34)))))))))))) (l (M 3 3 (M 2 31 (M 3 34 (M (-1) 38 (v 39)))))))))) (b 165 (b 162 (b 161 (l (C (-1) (V 15 (M (-1) 23 (v 46))))) (l (V 5 (M (-1) 13 (M 2 26 (M0 (-2) 31)))))) (b 163 (l (M 2 0 (M (-1) 2 (V 4 (M (-1) 12 (M (-1) 28 (V 31 (V 32 (M0 (-1) 44))))))))) (b 164 (l (C (-2) (v 11))) (l (V 2 (V 4 (V 5 (V 7 (V 9 (V 26 (M (-1) 28 (M (-4) 31 (M (-4) 34 (V 39 (M0 (-1) 40))))))))))))))) (b 168 (b 166 (l (C (-2) (v 22))) (b 167 (l (C 1 (v 2))) (l (C (-5) (v 16))))) (b 169 (l (M 2 0 (M (-2) 2 (M 4 3 (M (-1) 5 (V 9 (M 5 31 (V 32 (M 3 34 (M0 (-1) 44)))))))))) (b 170 (l (C (-3) (V 0 (V 3 (V 29 (M 3 31 (v 32))))))) (l (V 0 (V 3 (M (-1) 16 (V 22 (V 29 (M 3 31 (v 32))))))))))))))))
private def clauses :DB:=let p:=packedRow (readClause 10 6);(b 149 (b 74 (b 37 (p 0 37 4 0xfffffeeeeeeeeeeeeeeeeddddddddccccbba8 0x6401c6038807080e001fc07e01f407c01ec07a01e407801dc07601d407401cc07201c407001f80f807a03c01d80e807203801f01e01d01c01e038070181) (p 37 37 5 0x10842108421083def7bdef7bdef7bdef7bdef7bdef7bdef 0x1920390038e038c038a0388038603840382038003fc07f00fd01f803ec07d00f901f003dc07b00f501e803cc07900f101e003bc07700ed01d803ac07500e901d0039c07300e501)) (b 111 (p 74 37 8 0x48689088781830306830302848202828201818181818181818181010101010101010101010 0xfb7a7942b4aa838788f8f772eee9d4cabaa196ef5b8cf7746ee9d4cabebdbab8a09793898884ef91f854bebdb8acaba09e978e8988848d8290f774726ee9d4cab8a0968988f1ec0ee9dc82f4edba9fe585f60c83f50785f473eee9d4cac1aaa09782878cf37242a9f105f01d9bef0785ee69c99e84ed3889888387ec0188eb6a4c83eae8c9bf84ea69409e84e8674a83e66502e46302e26102e05f02de5d02dc5b02da5902d85702d65502d401d301d201d101d001cf01ce01cd01cc01cb01ca01) (p 111 38 8 0xd7e0e035ce35c5cef2a13e352c232323ced75050a8789858c53520aa508f86357d585088a050 0x1873b9c2cf3e9ecea715f96cb25328abc6a2f1387426090db79605f1d8cc39dce1679f4f67538afcb6592994562ab17874261104b79b0631d8cc39dc7d3d9d4e2bf2d964a6511dac55a2f0e84c220903b79b0631c4da04a2b70b8dc394ea54a9e4e2c12f94c8e3d578d45e271188426010dac0b634933b8f456170d87375a69b409c5825f2991c7ab1558bc4e231084c22012b86c39bad350a6d2e816097ca64758ab45e27118843a0105adcb61ccf50a5cfa7b3a9c5825f2c94ca24758ab45e271188426110481c020b358733ce2c12f94ca24758aac5e271188426110091c619ea752a64fe1b164da04a2b60b87aa4ae55098a085d60f11891541e20e42983c361cdd69a6d026f5faecb6532792d6645188bc4e210086d6e5b0d87375a6a14da5d026f5faecba5b2993c96b5228f4622f1382cbe18dd69a9d4a994a9fc4725b70d9c841f7c6f104fbba6a6865df5edd6ed755d550cfcb4242f783edca7d7bba5f5edd5c50cfcbc4c4427787616fc7abcddce93e9c4aa431f84c22090380c87d3bba6f55d550cb42edc5616f479bb952a14b9f4ea675d974ae5516825be0b6c2dc06570a3d99dbe030bff89bb0784c1a03037eba50e853a9a57a572a90c7e2d05adc9611037920cd2550383c460ef7793b9bad354a5512833495ca6075b8fc1a0b017921cea692c8b43a1b07b616e3b048120ca60f0b803c9b6853e9ecd255168240ed8018dff7774c3abfca19687db8afefaedbaa99683ec0189fe797774bebde6b4aaa197938483878190fdf97754d0cbc1bebdbab4aeaa96848385ec0193fd7bf94bb48385fc0789))) (b 223 (b 186 (p 149 37 8 0xb33e6b7d2c2c503ebc2847e9bc352ca1d7bcce743ea19898f259478f9847b3e9627daaaa35 0x19ccde1ca14b9bd7ebb2e96ca64f25ad48a311789c164f3e1d8e55a076f06cf17ebb2d9145e271187c3203179ccde1d155faf4b653228bc4e23058dce93e895d84ce132934084cda6b3153a95367f1e88cd262a752a547a1b31873bd4ea54a9c57e5b299147a3b578d45e270986d6053b43a376e13324891c76296c80c3e6323873b99e953e9d4e2bf2d964a63b578d45e270e84c12070d80d60673195c3a2aee67a54e2bf2d94d562d1187426116c00d585330499e47a2b0b9736c5e290996c39decf38afcb653289147ab1558bc4e117511cb61cef70b3cfa7b3a9c57e5b2c94ca23d58ab45e270481dd4ca2f96c39ded753a95368138afcb653228f562ab1789c22ea29873bdaea752a6d02cd5f96cae53228f476b1568bc4e0775328b6592b779cca6451c8dc5e2709ba866543b588d44a150d94c39dea5499d57e5b2c94ca2451eb2c5e270291ca24f0e77a9ceabf2d964a6451eb2c5e270290c9a1cef53a54eabf2d964a6451eb2c5e270290c8e431d8cc39dccf3e9d4e2bf2d964a6511dac5562f0e86426110481dd46b1d8cc4e1cee5e945be0b1392bb93a9743aec161f2489c39b6a14fa257e5d2d9145adf07b607e331787395b6993fafcb653289145e270380c86447b3884c22df6c07c76330e8abb97e5b2994476b1568b4461d03b7db0b72790c39dacf3e9ecea715f96cb253288ed62ad1a8bc4e1d098240edf7519c80e2592b89c2e130886c062b1f8736d9ebf5e96ca651228bc4e0b1b8fc39dccf50a5d7ebb2e96ca651228bc4e0b6f03c963f0e679d4e2bf2d964a65122b2c5e27098440a0f258f4722e7f2885) (p 186 37 9 0x381810040181406030189426167046bc351e8f28411af047023d66d7701899d04598d530c51aba51eaa 0x1eee8ddd3d8b70deee8ddd3df0beee8e6e4ddd3d80fe9dbcb07ecea05e8e7ddd309dad805d5d105d4d205a2d067b218bc399e7f3e9ed9a7131afd765d2d95ca63b578d45e210c84c1a09602f194b041a0c762f138733cfebf5e96ca6451789c16052195c4e1d1567afd765d2d94d66ab1789c2205602d1584f4fa4d2e9b0e53a95428337afd765d2d94ca24f25acc8ab1568c45e27068141e734ea4d2e83178733d42853fafd765d2d94ca24558ab45e271182cbeab53a8d26990e53a954297429bd7ebb2e96ca6512792d66b1568c45e27108340e7754a8a5d06532792d6645188bc4e210082c7ea551a7a0ca64f25acc8a311789c4201058fd40a6451dac55a210088d3a974c8733d428537afd765d2d94ca24f25acc8a3b58ab4622f138840e0b019cd2695478733d2e855faecb6532892d664558ab45e2703804160f2fa5d1a1ca752a852e8337afd765d2d94ca24f25acc8a3b58ab4622f13884020b39a550e83178733d4297429fd8e6b5faecba5b299448a2f13b20160331a423516bf5d96c7639198b4420707b60063f0e67a852e6f5faecba5b299449e4b5a914622f1382c9e833f8cc5e270e779fd926d6199d7e5b29945622f1388402c40297d1a8317872852e7f649b58a695faecba5b5c93492451789c460b0198d117ebb2d94c8a073083c062b4195c762f0e8abbd9e7f39afcb65359915562f0a80568d95616c399ea752a852e6f5faecba5b299449e4b5991476b1568c45e2103804160f6c9cc399ea14b9bd7ebb2e96ca6512792d6a45188bc16d927a119c1a0b0785c662f0e679fccabf5e96ca651228bc16d90190cce3f3b8733d468f43afcba5b299448ab1558bc22c06cab0ae81174c9e456173192476333b8733d42974aa24fa7b3aaecba59298bc12070583db2033398cbe1ca752a557ebd2d94c8a3d1782db23f399bc3a2a6f5faecb6532792d6645188bc4e015b92)) (b 260 (p 223 37 7 0x1860463a35941f3e6a8d8508ea08188e814114668d478ee1440a1428508ec1428 0x3df960bddb763d5b01720038cc5ddcdb67b7db01f25772ec1e331772b6c263315772c55adf6c2dc4642cf58ab5beea0d8cbb9b6cf6f360363eee67aedbc171f67b2c1fbb873f7ac02e3b19773859eb16f360463b19772c55ade6c07f76de9ec04e081e0d882c35bad360ac55ab70fcfc1b107cfc1b1ab098781c31bad307883901623120586c39bad35faed6e1f0d87375a6bf5dad43fbb776f4f62dc37d7bba77827cfbba76f7f62dc3e16f479bb9d2df6c2dc4616f479bb976df6c2dc47cbbba7776f4f3762dc4e130680c0dfae95eadc460ef7793b9bad35b87ff7774fcdb85fefaedec04fdf9776c04) (p 260 38 7 0x1020b2cbe8f1e3d96a6282c7cc102330f9410588d01a58b0d183082811411e3c0 0x6c40ef40e57155dac426934389b6d76b358ab5b0274ea4d2d76b15686d26974c5dacd62ad0fa752e98bb59ac55a1f49a551d76b358ab43e8d4389b6d76b358ab5b0274aa1b1d76c80bbbb505a344db6c95dac55ad811a33258abb0995cee2abb58b6436eecec6b7642eeed7641e76bb6583d8f502ccddcbb58ba9b21bdd63d5b0136e072f8ebb96e132f5eb641f4eeedc1e2ab7059ccdd76b5099ccde2abd099d2ec17bec0176adc17bb62dc1e32ee6db3d62df6c2dc466007df63d40f2d77b3d62ad753283e5aef6bb3562ea6507f7ebe6d8d6f56507))))
private def wt :DB:=let p:=packedRow (readWeight 10 5 214);(b 196 (b 145 (p 94 51 8 0x8b166f74d64a19160f0d0d0d747927219359632395110d602f5f3f16482521578b2b2f4169575b09111136161613170d120f13 0x80c1082200cc3060c41831831860c33030d092c1e309130c6c6186318cc331866185c812a432070618631a10a508c8285b88830600404280c68382845780e0e0e685c38380c0c080c10602220a2160889091090848ca441c4cb072a0a5052829416308530f06318cc318cc630661d42e488531983630c6618c31b066631817210d9a4c24b27b380f7323cf3c0408a0f3c1e7868c1a23c5024783f84a0209418248418616a1a28a0905011051061040a0b035244931038ca2b45145002288145028a16054281628c83caa0a505861084e1946279845117c60bc391c239a0170c91e2040c61863030fc483633131a1b33533048d340e867a8216be224c5416248c2520712898503f2294086847a912108340b4423c28a14140408a425028205b4a02141f9d9ce5de8270ec718f2a05cc1c103618636302c550a1ef0209418a89218610e1a8a108c10a890498c44b82e030640818c606a98619206c0cac0a55059210d884cf082468a0719241c2d83955505282a120e54161984) (p 145 51 8 0x5faf5211468211cf343c40191d2e131327137f1231b66b160f38d154892b134a4757d3182234461552b225393c4d11d5c5ae16 0x6142424440c42221c09a4884a1042021081c308710c1020860104141c10415011c0d909110890a08450911024aa0a23110a121421a18848bc081040242e7ae41240841040e4081b6a056828282829184650785a140c0c7814507864881828780488282216a14514ca40e48c24944949180e4ca48944898a480e32d9072aaaa8292249149180e2241c45838761246309cd20a060c42020361830ca0318348f0c60c344c0701013cebaf06f011e183c781141250a143c14709303c2890820b88121e04421842150821444114c70842c2cb072a0acb2d9c5928920f10844072100804108308442108f210420d068e06404068b80e1331c3663133119112111098660630c1809c70230d3041046181101068d1499299072aa0a224109109312122104c8448122122a24420902110c08841109422104160807071e1317010a008a0a0a0f350282828884440083020404c45556814824314090a49328964b07a98cc9998e18cd9824aaa0a22262212088a1208a4048f023c0408a032850a1ef0142880690e8506104022a1e22524920730b21216219a04a24a32998c9848391044884a088844444274a0ad0b8145a0180c3c130f0783c2d5a074261f0601e260616c2426139192d30051401818f098f0f0f16c10505030a098e83048688f1e3c80081140c50a143cf02850a10a060c10281041e22d83)) (b 247 (p 196 51 9 0x984c2e330584c16070381c0e0f0389c0d130781a76068341a0d068b81a14068341a0d06836c6371fab4c6ed291484eca3bb28fe4329184ce1b 0x1925af4ef258fa561a49908f56f3ef2e3957cbb98d61a75b5d7bc7bd98def163157c3bc98bef16203820e143860e115fa87830e0165f7a39f91776f793fe1bf70733d92fab3ca3fc0de9678de1d5db89d385bdbb81c77ddf21f70f987c83e01b6eeb5ee6c97b03d5945d01e70f307883c01df0fea183a89750c6a0d42860040081600883f938058ca49c0b06b0939380224fc750220224300419410c400088bd1192248a4a20714545212c92a120e0821479ce021a034908d45c40820d20841b6c85470d0508950448c44c78c44cc3012825010a11765bb61b220a91511b1b51285b2211110a0a22515103030e11c0b8e371cf871ce33b82f02e38dc73e1c738cee0b088eee8e130804203020210302041814c040408580408120a140420c038790442082284a380845108a5084810b0106082010202202020410144080408380408140a140412403c02845204811010b8c471b0e5283010587744417744444309909110890a084509110264d26ccc8988cc6c4ccd910133319b308884cd8f198cccf0c24aaaa82) (p 247 51 8 0xcc3cbade4e724e6060457260a84ed56060a89fc3184e7b33367226260e3c0e8d600e84453c26369f0e660e262e2e6626262e36 0x5aa5694176310d5bb10b3275e979aed634961131480969e8efb54b2643c5cb32735a8954c3b1dafe6c2fd7a8a2f35dac692c226285a7a3be9699564ac82bc79d8ed7f36236c086a28bcd76b1a4b0898a169e8efc5a52491c86405a7a3bd168af4bcd76b1a4b0898a169e8ef65a0cf67336445a7a3bd166179aed634962285a7a3bd565979aed634962285a7a3bd56547cb91d2d3d1de7b257a5e6bb58d25844c50b4f477b2c72f35dac692c450b4f477aac67dae1025b8e2f5145e6bb58d25844c50b4f477cac55e96113142d3d1de8b0dfebc4aaf8ab1a2bc655ebd45179aed634961131484169e8efbd845e6bb58d2588a169e8ef55825e6bb58d2588a169e8ef55f7006c2f12af97fc0d145e6bb58d25844c5210ef957e598b2be2b0745179aed63496113142d3d1df1af8aafc7d25578ff86a28bcd76b1a4b0898a422025a7a3beb6c408583c322687882ae16914578ff86a28bcd76b444b31285421dedaee105a7a3bcbebee635af4ef357457879661cb459aca105a7a3bd9b95af4ef26d96bd3bc9b50d625684169e8ef36c035715a129c7da28bcd76b3d5b1082d3d1defab4aafd43c094b082d3d1dead606aa2ac18bcd730c154ca52ec0cb4f477baa9323f2025a7a3bcf54156085a7a3bcda75af4ef26928e896bd3bcd50955f89c48a2600fb45179aed67ac04b4f477c7321d04acc2cffcf7676ff2d7a77b33e1cead7a77933722b5e9de5cd6d2d7a779730b3f52b1323eff0c8b5e9deccbad7a77932cb5e9de4ca2b2d7a779726abecb5e9de6)))
private theorem chk94:chunk atoms clauses wt 85 214 94 200:=cS (by decide +kernel)
private theorem chk294:chunk atoms clauses wt 85 214 294 4:=cS (by decide +kernel)
theorem cut {zH zQ zR zT zY za zb zd ze zF zg zg1 zh zi zk zl zm zo zs zU zv zX zy zyy zZz zzd:ℤ}
(h0:(ze>=0)) (h1:(ze<=1)) (h2:(zi>=0)) (h3:(zi<=ze)) (h4:(zb>=0)) (h6:(zH>=0)) (h7:(zH<=(ze-zi))) (h8:(za>=0)) (h9:(zh>=(-zi))) (h10:((za+zh)=((2*zo)+zy))) (h12:(zm>=0)) (h13:(zm<=(2*(zo+(2*zg))))) (h14:(((2*((zm+1)/2))-(2*zi))<=zk)) (h16:(zy>=0)) (h18:(zF>=0)) (h19:(zF<=1)) (h20:(zzd>=0)) (h21:(zo=((2*zd)+zF))) (h22:(zQ=(zd+(2*zg1)))) (h26:((-((max (za+(3*zi)) (max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh)))+1))<=(4*zT))) (h28:(zg>=0)) (h31:((zl%2)=zF)) (h34:(((zT+zk)+(3*zi))>=0)) (h35:((4*zR)>=(((-(max (za+(3*zi)) (max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh))))-1)+ze))) (h37:(((((zo+zg)-za)-zR)-(((max 0 (((((zo+(2*zg))-((zm+1)/2))-za)-ze)+zi))+1)/2))<=zQ)) (h39:(zyy>=0)) (h40:((zg=0)\/(zyy=0))) (h41:((2*zX)=(((zk+(4*zH))-(2*za))-(4*zR)))) (h42:((2*zY)=((((zo+(2*zg))-zl)-(2*za))-(4*zR)))) (h43:(zU=((((zo+(2*zg))+zT)-za)-(2*zR)))) (h44:(zZz=((((zo+zg)+zyy)-za)-zR))) (h45:(((zX>=zY)\/(zX>=0))/\((zY>=zX)\/(zY>=0))/\((zX<=0)\/(zY<=0)))) (h46:(((zU>=zZz)\/(zU>=zY))/\((zZz>=zU)\/(zZz>=zY))/\((zY>=zU)\/(zY>=zZz)))) (h56:(((ze+zo)+(2*zyy))>=0)) (h58:(zg=zg1)) (h59:(zy=zF)) (h60:(zl<=((2*zs)-zo))) (h62:((zs>0)->(zl=((2*zs)-zo)))) (h63:(zyy=zzd)) (h64:(((((((((15*zk)-(20*zs))+(3*za))+(6*zd))+(2*zo))-(za%2))+(50*zi))-(2*zb))>=0)) (h66:(((zg-zyy)%2)=0)) (h67:((zX%2)=0)) (h68:((zY%2)=0)) (h69:((zU%2)=0)) (h71:(((zR-zT)%4)=0)) (h72:(((zg-zyy)-((zg-zyy)%4))<=zv)) (h80:(((((zg-zyy)-zZz)+zX)-(2*((zX/2)%2)))<=zv)) (h81:(((((zg-zyy)-zZz)+zY)-(2*((zY/2)%2)))<=zv)) (h82:(((zg-zyy)-(2*((zZz/2)%2)))<=zv))
 :0<=(((((((0+(zk*1))+(zl*(-1)))+(zd*(-2)))+(zo*1))+(zi*4))+(zyy*4))+(zv*2)):=by
 by_contra! bad
 let zdv0:ℤ:=((((za+ze)-zi)-zm)/2)
 let zdv1:ℤ:=((zm+1)/2)
 let zmm6:ℤ:=(max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh))
 let zmm7:ℤ:=(max (za+(3*zi)) (max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh)))
 let zdv10:ℤ:=(zl/2)
 let zmm11:ℤ:=(max 0 (((((zo+(2*zg))-((zm+1)/2))-za)-ze)+zi))
 let zdv12:ℤ:=(((max 0 (((((zo+(2*zg))-((zm+1)/2))-za)-ze)+zi))+1)/2)
 let zdv14:ℤ:=(zo/2)
 let zdv15:ℤ:=(((za+(3*(ze-zi)))+1)/2)
 let zmm16:ℤ:=(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze))
 let zmm17:ℤ:=(max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1))
 let zdv19:ℤ:=(za/2)
 let zdv20:ℤ:=((zg-zyy)/2)
 let zdv21:ℤ:=(zX/2)
 let zdv22:ℤ:=(zY/2)
 let zdv23:ℤ:=(zU/2)
 let zdv24:ℤ:=(zZz/2)
 let zdv25:ℤ:=((zR-zT)/4)
 let zdv26:ℤ:=((zg-zyy)/4)
 let zdv30:ℤ:=((zX/2)/2)
 let zdv31:ℤ:=(((zg-zyy)/2)/2)
 let zdv32:ℤ:=((zY/2)/2)
 let zdv36:ℤ:=((zZz/2)/2)
 refine close atoms clauses wt 294 85 214 3 chk294 rfl (b 24 (b 12 (b 6 (b 3 (b 1 (l zH) (b 2 (l zQ) (l zR))) (b 4 (l zT) (b 5 (l zY) (l za)))) (b 9 (b 7 (l zb) (b 8 (l zd) (l zdv0))) (b 10 (l zdv1) (b 11 (l zdv10) (l zdv12))))) (b 18 (b 15 (b 13 (l zdv14) (b 14 (l zdv15) (l zdv19))) (b 16 (l zdv20) (b 17 (l zdv21) (l zdv22)))) (b 21 (b 19 (l zdv23) (b 20 (l zdv24) (l zdv25))) (b 22 (l zdv26) (b 23 (l zdv30) (l zdv31)))))) (b 36 (b 30 (b 27 (b 25 (l zdv32) (b 26 (l zdv36) (l ze))) (b 28 (l zF) (b 29 (l zg) (l zg1)))) (b 33 (b 31 (l zh) (b 32 (l zi) (l zk))) (b 34 (l zl) (b 35 (l zm) (l zmm11))))) (b 42 (b 39 (b 37 (l zmm16) (b 38 (l zmm17) (l zmm6))) (b 40 (l zmm7) (b 41 (l zo) (l zs)))) (b 45 (b 43 (l zU) (b 44 (l zv) (l zX))) (b 47 (b 46 (l zy) (l zyy)) (b 48 (l zZz) (l zzd))))))) (Trace75.append chk94 ?_)
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
 ·change 0<=(-1)*zs\/0<=zl+(zo+((-2)*zs))\/False
  clear*-h62
  first | omega | grind only
 ·change 0<=(-1)+(za+(zmm16+((-1)*zmm17)))\/0<=(-1)*zmm17\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)*zdv1+((-2)*ze+(zi+(zmm16)))\/0<=(-1)*zdv15+(zmm16)\/False
  clear * -
  first | omega | grind only
 ·change 0<=zY+((-1)*zU)\/0<=zY+((-1)*zZz)\/False
  clear*-h46
  first | omega | grind only
 ·change 0<=zY\/0<=zY+((-1)*zX)\/False
  clear*-h45
  first | omega | grind only
 ·change 0<=(-1)*zg\/0<=(-1)*zyy\/False
  clear*-h40
  first | omega | grind only
 ·change 0<=(-1)*za+((-1)*zdv1+((-1)*ze+(2*zg+(zi+((-1)*zmm11+(zo))))))\/0<=(-1)*zmm11\/False
  clear * -
  first | omega | grind only
 ·change 0<=za+(3*zi+((-1)*zmm7))\/0<=zmm6+((-1)*zmm7)\/False
  clear * -
  first | omega | grind only
 ·change 0<=za+((-1)*zh+(2*zi+(2*zm+((-1)*zmm6))))\/0<=(-1)*ze+(4*zi+(4*zm+((-1)*zmm6)))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)+(2*zd+((-4)*zi+((-1)*zk+(zl+((-1)*zo+((-2)*zv+((-4)*zyy)))))))\/False
  clear*-bad
  first | omega | grind only
 ·change 0<=2*zdv24+((-4)*zdv36+((-1)*zg+(zv+(zyy))))\/False
  clear*-h82
  first | omega | grind only
 ·change 0<=1+((-1)*zdv24+(2*zdv36))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)*zY+(2*zdv22+((-4)*zdv32+((-1)*zg+(zv+(zyy+(zZz))))))\/False
  clear*-h81
  first | omega | grind only
 ·change 0<=2*zdv21+((-4)*zdv30+((-1)*zg+(zv+((-1)*zX+(zyy+(zZz))))))\/False
  clear*-h80
  first | omega | grind only
 ·change 0<=1+((-1)*zdv22+(2*zdv32))\/False
  clear * -
  first | omega | grind only
 ·change 0<=zdv22+((-2)*zdv32)\/False
  clear * -
  first | omega | grind only
 ·change 0<=1+((-1)*zdv20+(2*zdv31))\/False
  clear * -
  first | omega | grind only
 ·change 0<=zdv20+((-2)*zdv31)\/False
  clear * -
  first | omega | grind only
 ·change 0<=1+((-1)*zdv21+(2*zdv30))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-4)*zdv26+(zv)\/False
  clear*-h72
  first | omega | grind only
 ·change 0<=3+(4*zdv26+((-1)*zg+(zyy)))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)*zR+(zT+(4*zdv25))\/False
  clear*-h71
  first | omega | grind only
 ·change 0<=zR+((-1)*zT+((-4)*zdv25))\/False
  clear * -
  first | omega | grind only
 ·change 0<=2*zdv23+((-1)*zU)\/False
  clear*-h69
  first | omega | grind only
 ·change 0<=(-2)*zdv23+(zU)\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)*zY+(2*zdv22)\/False
  clear*-h68
  first | omega | grind only
 ·change 0<=zY+((-2)*zdv22)\/False
  clear * -
  first | omega | grind only
 ·change 0<=2*zdv21+((-1)*zX)\/False
  clear*-h67
  first | omega | grind only
 ·change 0<=(-2)*zdv21+(zX)\/False
  clear * -
  first | omega | grind only
 ·change 0<=2*zdv20+((-1)*zg+(zyy))\/False
  clear*-h66
  first | omega | grind only
 ·change 0<=(-2)*zdv20+(zg+((-1)*zyy))\/False
  clear * -
  first | omega | grind only
 ·change 0<=2*za+((-2)*zb+(6*zd+(2*zdv19+(50*zi+(15*zk+(2*zo+((-20)*zs)))))))\/False
  clear*-h64
  first | omega | grind only
 ·change 0<=za+((-2)*zdv19)\/False
  clear * -
  first | omega | grind only
 ·change 0<=zyy+((-1)*zzd)\/False
  clear*-h63
  first | omega | grind only
 ·change 0<=(-1)*zyy+(zzd)\/False
  clear*-h63
  first | omega | grind only
 ·change 0<=(-1)*zl+((-1)*zo+(2*zs))\/False
  clear*-h60
  first | omega | grind only
 ·change 0<=(-1)*zF+(zy)\/False
  clear*-h59
  first | omega | grind only
 ·change 0<=zF+((-1)*zy)\/False
  clear*-h59
  first | omega | grind only
 ·change 0<=zg+((-1)*zg1)\/False
  clear*-h58
  first | omega | grind only
 ·change 0<=1+((-1)*za+((-1)*zmm16+(zmm17)))\/False
  clear * -
  first | omega | grind only
 ·change 0<=zdv15+((-1)*zmm16)\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)*za+(2*zdv15+((-3)*ze+(3*zi)))\/False
  clear * -
  first | omega | grind only
 ·change 0<=1+(za+((-2)*zdv15+(3*ze+((-3)*zi))))\/False
  clear * -
  first | omega | grind only
 ·change 0<=ze+(zo+(2*zyy))\/False
  clear*-h56
  first | omega | grind only
 ·change 0<=1+(2*zdv14+((-1)*zo))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-2)*zdv14+(zo)\/False
  clear * -
  first | omega | grind only
 ·change 0<=zR+(za+((-1)*zg+((-1)*zo+((-1)*zyy+(zZz)))))\/False
  clear*-h44
  first | omega | grind only
 ·change 0<=(-1)*zR+((-1)*za+(zg+(zo+(zyy+((-1)*zZz)))))\/False
  clear*-h44
  first | omega | grind only
 ·change 0<=2*zR+((-1)*zT+(za+((-2)*zg+((-1)*zo+(zU)))))\/False
  clear*-h43
  first | omega | grind only
 ·change 0<=4*zR+(2*zY+(2*za+((-2)*zg+(zl+((-1)*zo)))))\/False
  clear*-h42
  first | omega | grind only
 ·change 0<=(-4)*zR+((-2)*zY+((-2)*za+(2*zg+((-1)*zl+(zo)))))\/False
  clear*-h42
  first | omega | grind only
 ·change 0<=(-4)*zH+(4*zR+(2*za+((-1)*zk+(2*zX))))\/False
  clear*-h41
  first | omega | grind only
 ·change 0<=4*zH+((-4)*zR+((-2)*za+(zk+((-2)*zX))))\/False
  clear*-h41
  first | omega | grind only
 ·change 0<=zyy\/False
  clear*-h39
  first | omega | grind only
 ·change 0<=zQ+(zR+(za+(zdv12+((-1)*zg+((-1)*zo)))))\/False
  clear*-h37
  first | omega | grind only
 ·change 0<=2*zdv12+((-1)*zmm11)\/False
  clear * -
  first | omega | grind only
 ·change 0<=1+((-2)*zdv12+(zmm11))\/False
  clear * -
  first | omega | grind only
 ·change 0<=za+(zdv1+(ze+((-2)*zg+((-1)*zi+(zmm11+((-1)*zo))))))\/False
  clear * -
  first | omega | grind only
 ·change 0<=1+(4*zR+((-1)*ze+(zmm7)))\/False
  clear*-h35
  first | omega | grind only
 ·change 0<=zT+(3*zi+(zk))\/False
  clear*-h34
  first | omega | grind only
 ·change 0<=(-2)*zdv10+((-1)*zF+(zl))\/False
  clear*-h31
  first | omega | grind only
 ·change 0<=2*zdv10+(zF+((-1)*zl))\/False
  clear*-h31
  first | omega | grind only
 ·change 0<=(-2)*zdv10+(zl)\/False
  clear * -
  first | omega | grind only
 ·change 0<=zg\/False
  clear*-h28
  first | omega | grind only
 ·change 0<=1+(4*zT+(zmm7))\/False
  clear*-h26
  first | omega | grind only
 ·change 0<=(-1)*zmm6+(zmm7)\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)*za+((-3)*zi+(zmm7))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)*za+(zh+((-2)*zi+((-2)*zm+(zmm6))))\/False
  clear * -
  first | omega | grind only
 ·change 0<=ze+((-4)*zi+((-4)*zm+(zmm6)))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)*zQ+(zd+(2*zg1))\/False
  clear*-h22
  first | omega | grind only
 ·change 0<=(-2)*zd+((-1)*zF+(zo))\/False
  clear*-h21
  first | omega | grind only
 ·change 0<=2*zd+(zF+((-1)*zo))\/False
  clear*-h21
  first | omega | grind only
 ·change 0<=zzd\/False
  clear*-h20
  first | omega | grind only
 ·change 0<=1+((-1)*zF)\/False
  clear*-h19
  first | omega | grind only
 ·change 0<=zF\/False
  clear*-h18
  first | omega | grind only
 ·change 0<=zy\/False
  clear*-h16
  first | omega | grind only
 ·change 0<=(-2)*zdv1+(2*zi+(zk))\/False
  clear*-h14
  first | omega | grind only
 ·change 0<=2*zdv1+((-1)*zm)\/False
  clear * -
  first | omega | grind only
 ·change 0<=1+((-2)*zdv1+(zm))\/False
  clear * -
  first | omega | grind only
 ·change 0<=4*zg+((-1)*zm+(2*zo))\/False
  clear*-h13
  first | omega | grind only
 ·change 0<=zm\/False
  clear*-h12
  first | omega | grind only
 ·change 0<=1+((-1)*za+(2*zdv0+((-1)*ze+(zi+(zm)))))\/False
  clear * -
  first | omega | grind only
 ·change 0<=za+((-2)*zdv0+(ze+((-1)*zi+((-1)*zm))))\/False
  clear * -
  first | omega | grind only
 ·change 0<=za+(zh+((-2)*zo+((-1)*zy)))\/False
  clear*-h10
  first | omega | grind only
 ·change 0<=(-1)*za+((-1)*zh+(2*zo+(zy)))\/False
  clear*-h10
  first | omega | grind only
 ·change 0<=zh+(zi)\/False
  clear*-h9
  first | omega | grind only
 ·change 0<=za\/False
  clear*-h8
  first | omega | grind only
 ·change 0<=(-1)*zH+(ze+((-1)*zi))\/False
  clear*-h7
  first | omega | grind only
 ·change 0<=zH\/False
  clear*-h6
  first | omega | grind only
 ·change 0<=zb\/False
  clear*-h4
  first | omega | grind only
 ·change 0<=ze+((-1)*zi)\/False
  clear*-h3
  first | omega | grind only
 ·change 0<=zi\/False
  clear*-h2
  first | omega | grind only
 ·change 0<=1+((-1)*ze)\/False
  clear*-h1
  first | omega | grind only
 ·change 0<=ze\/False
  clear*-h0
  first | omega | grind only
end Bill80xuDghha0
namespace Bill80xuDghhb0
private def atoms:At:=(b 134 (b 67 (b 33 (b 16 (b 8 (b 4 (b 2 (b 1 (l (v 32)) (l (C 1 (M0 (-1) 32)))) (b 3 (l (v 37)) (l (V 32 (M0 (-1) 37))))) (b 6 (b 5 (l (v 6)) (l (M (-1) 6 (v 37)))) (b 7 (l (v 0)) (l (M (-1) 0 (V 32 (M0 (-1) 37))))))) (b 12 (b 10 (b 9 (l (v 5)) (l (V 36 (v 37)))) (b 11 (l (M (-1) 5 (M (-1) 36 (M 2 45 (v 50))))) (l (V 5 (V 36 (M (-2) 45 (M0 (-1) 50))))))) (b 14 (b 13 (l (V 5 (M (-2) 8 (V 32 (M (-1) 37 (M0 (-1) 40)))))) (l (C 1 (M (-1) 5 (M 2 8 (M (-1) 32 (V 37 (v 40)))))))) (b 15 (l (v 40)) (l (M 4 34 (M (-1) 40 (M0 2 45)))))))) (b 24 (b 20 (b 18 (b 17 (l (C 1 (M (-2) 9 (v 40)))) (l (M 2 9 (M0 (-1) 40)))) (b 19 (l (M (-2) 9 (M 2 37 (v 38)))) (l (v 50)))) (b 22 (b 21 (l (C 1 (M0 (-1) 50))) (l (v 33))) (b 23 (l (C 1 (M0 (-1) 33))) (l (v 53))))) (b 28 (b 26 (b 25 (l (M 2 7 (V 33 (M0 (-1) 45)))) (l (M (-2) 7 (M (-1) 33 (v 45))))) (b 27 (l (M (-1) 1 (V 7 (M0 2 35)))) (l (V 5 (V 9 (M (-2) 34 (V 42 (M0 (-1) 45)))))))) (b 30 (b 29 (l (v 42)) (l (C 1 (M (-2) 31 (v 42))))) (b 31 (l (M 2 31 (M0 (-1) 42))) (b 32 (l (V 1 (V 2 (V 5 (V 31 (M (-1) 34 (M0 (-1) 45))))))) (l (V 32 (M (-4) 37 (M (-4) 40 (v 43))))))))))) (b 50 (b 41 (b 37 (b 35 (b 34 (l (M (-1) 5 (V 36 (M (-2) 37 (M (-2) 40 (v 43)))))) (l (M (-1) 5 (M (-3) 37 (v 44))))) (b 36 (l (M (-1) 43 (v 44))) (l (C 1 (M 4 3 (v 44)))))) (b 39 (b 38 (l (v 34)) (l (M (-2) 10 (v 39)))) (b 40 (l (C 1 (M 2 10 (M0 (-1) 39)))) (l (M 2 10 (V 33 (M0 (-1) 39))))))) (b 45 (b 43 (b 42 (l (M (-2) 10 (M (-1) 33 (v 39)))) (l (v 46))) (b 44 (l (V 3 (M 3 37 (v 38)))) (l (C 1 (M 4 2 (M (-1) 32 (v 44))))))) (b 47 (b 46 (l (V 5 (V 9 (V 32 (M (-2) 34 (M (-1) 37 (V 41 (M0 (-1) 45)))))))) (l (C 1 (M (-2) 11 (v 41))))) (b 48 (l (V 1 (V 2 (V 5 (V 11 (M (-1) 34 (M0 (-1) 45))))))) (b 49 (l (v 51)) (l (M 4 0 (M (-4) 2 (M (-2) 5 (V 38 (M0 (-2) 49))))))))))) (b 58 (b 54 (b 52 (b 51 (l (M (-4) 0 (M 4 2 (M 2 5 (M (-1) 38 (M0 2 49)))))) (l (M (-4) 2 (M (-2) 4 (M (-2) 5 (M 2 34 (M (-1) 39 (v 45)))))))) (b 53 (l (M 4 2 (M 2 4 (M 2 5 (M (-2) 34 (V 39 (M0 (-1) 45))))))) (l (M (-2) 2 (V 3 (M (-1) 5 (M 2 34 (V 45 (M0 (-1) 47))))))))) (b 56 (b 55 (l (M 2 2 (M (-1) 3 (V 5 (M (-2) 34 (M (-1) 45 (v 47))))))) (l (M (-1) 2 (M (-1) 5 (V 34 (V 45 (V 51 (M0 (-1) 52)))))))) (b 57 (l (V 2 (V 5 (M (-1) 34 (M (-1) 45 (M (-1) 51 (v 52))))))) (l (M (-4) 12 (v 36)))))) (b 62 (b 60 (b 59 (l (C 3 (M 4 12 (M0 (-1) 36)))) (l (M (-2) 13 (v 45)))) (b 61 (l (C 1 (M 2 13 (M0 (-1) 45)))) (l (V 7 (V 37 (M0 2 53)))))) (b 64 (b 63 (l (V 32 (V 45 (M0 2 51)))) (l (C 1 (V 5 (M (-2) 14 (M 3 32 (M0 (-3) 37))))))) (b 65 (l (M (-1) 5 (M 2 14 (M (-3) 32 (M0 3 37))))) (b 66 (l (M (-1) 34 (v 35))) (l (V 34 (M0 (-1) 35)))))))))) (b 100 (b 83 (b 75 (b 71 (b 69 (b 68 (l (V 33 (M0 (-1) 50))) (l (M (-1) 33 (v 50)))) (b 70 (l (M (-1) 39 (M (-1) 45 (M0 2 46)))) (l (M (-1) 51 (v 53))))) (b 73 (b 72 (l (V 51 (M0 (-1) 53))) (l (V 5 (M0 (-2) 15)))) (b 74 (l (C 1 (M (-1) 5 (M0 2 15)))) (l (M 2 5 (M (-2) 6 (M 6 7 (M 2 15 (M 50 37 (M 15 38 (M 2 45 (M0 (-20) 46)))))))))))) (b 79 (b 77 (b 76 (l (M (-2) 16 (V 34 (M0 (-1) 51)))) (l (M 2 16 (M (-1) 34 (v 51))))) (b 78 (l (M (-2) 17 (v 49))) (l (M 2 17 (M0 (-1) 49))))) (b 81 (b 80 (l (V 4 (M0 (-2) 18))) (l (M (-1) 4 (M0 2 18)))) (b 82 (l (M (-2) 19 (v 47))) (l (M 2 19 (M0 (-1) 47))))))) (b 91 (b 87 (b 85 (b 84 (l (M (-2) 20 (v 52))) (l (M 2 20 (M0 (-1) 52)))) (b 86 (l (V 2 (M (-1) 3 (M0 (-4) 21)))) (l (M (-1) 2 (V 3 (M0 4 21)))))) (b 89 (b 88 (l (C 3 (M 4 22 (M (-1) 34 (v 51))))) (l (M (-4) 22 (v 48)))) (b 90 (l (V 2 (M (-1) 3 (M0 (-2) 23)))) (l (C 1 (M (-1) 2 (V 3 (M0 2 23)))))))) (b 95 (b 93 (b 92 (l (V 23 (M0 (-2) 24))) (l (C 1 (M (-1) 23 (M0 2 24))))) (b 94 (l (V 17 (M0 (-2) 25))) (l (C 1 (M (-1) 17 (M0 2 25)))))) (b 97 (b 96 (l (V 16 (M0 (-2) 26))) (l (C 1 (M (-1) 16 (M0 2 26))))) (b 98 (l (V 18 (M0 (-2) 27))) (b 99 (l (C 1 (M (-1) 18 (M0 2 27)))) (l (V 16 (V 17 (V 18 (M0 (-2) 28))))))))))) (b 117 (b 108 (b 104 (b 102 (b 101 (l (C 1 (M (-1) 16 (M (-1) 17 (M (-1) 18 (M0 2 28)))))) (l (M (-4) 29 (v 47)))) (b 103 (l (M 4 29 (M0 (-1) 47))) (l (M 2 17 (M (-4) 25 (M (-1) 34 (V 48 (M (-1) 49 (V 51 (v 52)))))))))) (b 106 (b 105 (l (M (-1) 4 (M 2 18 (M (-4) 27 (M (-1) 34 (V 48 (V 51 (v 52)))))))) (l (C 1 (M (-1) 20 (M0 2 30))))) (b 107 (l (M 2 20 (M (-4) 30 (M (-1) 34 (V 48 (v 51)))))) (l (C (-1) (M (-1) 5 (M (-11) 37 (M (-3) 38 (M 3 39 (M (-4) 48 (M0 (-8) 51))))))))))) (b 112 (b 110 (b 109 (l (M (-1) 5 (M (-1) 9 (M 2 34 (M (-1) 42 (v 45)))))) (l (M0 (-1) 42))) (b 111 (l (V 5 (M (-1) 36 (M 2 37 (M 2 40 (M0 (-1) 43)))))) (l (M (-1) 32 (M 4 37 (M 4 40 (M0 (-1) 43))))))) (b 114 (b 113 (l (V 5 (M 3 37 (M0 (-1) 44)))) (l (V 43 (M0 (-1) 44)))) (b 115 (l (M (-1) 5 (M (-1) 9 (M (-1) 32 (M 2 34 (V 37 (M (-1) 41 (v 45)))))))) (b 116 (l (M0 (-1) 41)) (l (v 4))))))) (b 125 (b 121 (b 119 (b 118 (l (V 4 (M0 (-1) 49))) (l (V 4 (M0 (-1) 47)))) (b 120 (l (V 4 (M0 (-1) 52))) (l (M0 (-1) 35)))) (b 123 (b 122 (l (M0 (-1) 53)) (l (V 32 (M (-1) 33 (M0 4 53))))) (b 124 (l (V 32 (M (-4) 35 (M0 4 53)))) (l (M0 (-1) 46))))) (b 129 (b 127 (b 126 (l (V 39 (V 45 (M0 (-2) 46)))) (l (M0 (-1) 32))) (b 128 (l (C (-1) (v 33))) (l (C (-2) (v 38))))) (b 131 (b 130 (l (M 2 0 (M (-2) 2 (M (-1) 5 (M0 (-1) 49))))) (l (M0 (-1) 38))) (b 132 (l (V 22 (v 51))) (b 133 (l (C (-1) (v 16))) (l (C 1 (M (-1) 16 (M0 2 22)))))))))))) (b 201 (b 167 (b 150 (b 142 (b 138 (b 136 (b 135 (l (v 2)) (l (V 5 (V 7 (V 25 (M (-1) 33 (V 36 (M0 (-2) 45)))))))) (b 137 (l (v 7)) (l (C 1 (V 7 (M 10 37 (M 3 38 (M 2 45 (M0 (-4) 46))))))))) (b 140 (b 139 (l (M0 (-1) 2)) (l (C (-3) (v 34)))) (b 141 (l (M (-1) 21 (M (-1) 29 (V 37 (V 45 (v 53)))))) (l (C (-2) (v 2)))))) (b 146 (b 144 (b 143 (l (C (-1) (M0 (-1) 20))) (l (C (-1) (M0 (-1) 48)))) (b 145 (l (M (-1) 0 (V 2 (V 17 (v 45))))) (l (C (-1) (v 22))))) (b 148 (b 147 (l (C 1 (M0 (-1) 16))) (l (C (-1) (V 16 (M (-1) 20 (V 36 (V 37 (v 51)))))))) (b 149 (l (C 1 (V 5 (M 3 7 (M 10 37 (M 3 38 (M0 (-4) 46))))))) (l (C (-5) (v 38))))))) (b 158 (b 154 (b 152 (b 151 (l (C 3 (M 2 2 (V 5 (V 20 (M 3 29 (M (-2) 34 (M 3 37 (V 51 (v 53)))))))))) (l (V 27 (M0 (-1) 29)))) (b 153 (l (C 2 (V 2 (M 2 29 (M (-1) 33 (M (-1) 34 (M 2 37 (V 45 (V 50 (v 51)))))))))) (l (C 5 (v 3))))) (b 156 (b 155 (l (C (-5) (V 0 (M (-1) 17 (V 25 (v 38)))))) (l (C (-5) (M 2 0 (M (-2) 17 (M 2 25 (v 38))))))) (b 157 (l (C (-5) (M 3 0 (M (-3) 17 (M 3 25 (v 38)))))) (l (C (-2) (M0 (-1) 29)))))) (b 162 (b 160 (b 159 (l (V 8 (v 9))) (l (C (-1) (V 16 (M0 (-1) 26))))) (b 161 (l (C (-2) (M (-1) 2 (M (-1) 5 (M (-8) 37 (M (-2) 38 (M 2 39 (M (-3) 48 (M0 (-6) 51))))))))) (l (C (-1) (v 13))))) (b 164 (b 163 (l (V 5 (V 7 (V 12 (V 33 (M (-1) 45 (M0 (-1) 50))))))) (l (C (-1) (v 5)))) (b 165 (l (C 1 (v 2))) (b 166 (l (C (-1) (M (-1) 0 (V 3 (M (-1) 17 (M 3 21 (v 49))))))) (l (C (-2) (v 7))))))))) (b 184 (b 175 (b 171 (b 169 (b 168 (l (C (-1) (V 2 (V 19 (M (-1) 34 (M (-4) 37 (M (-1) 38 (M 2 39 (M (-1) 46 (M (-2) 48 (M0 (-4) 51))))))))))) (l (C 1 (M (-1) 14 (V 32 (M (-2) 37 (M0 (-1) 51))))))) (b 170 (l (C (-2) (M (-1) 2 (M (-1) 5 (M (-7) 37 (M (-2) 38 (M 2 39 (M (-3) 48 (M0 (-6) 51))))))))) (l (M 3 3 (M (-1) 37 (M (-1) 40 (v 44))))))) (b 173 (b 172 (l (C (-1) (v 7))) (l (C 2 (v 2)))) (b 174 (l (M (-1) 0 (V 2 (V 5 (M (-1) 7 (V 17 (M (-1) 31 (M (-1) 33 (M (-1) 34 (v 42)))))))))) (l (M (-1) 0 (M 2 2 (M 2 5 (M (-1) 17 (V 25 (M (-1) 33 (M (-2) 34 (V 35 (V 42 (M (-1) 45 (v 49))))))))))))))) (b 179 (b 177 (b 176 (l (V 2 (V 5 (V 7 (M (-1) 17 (M 2 25 (V 28 (V 31 (M (-1) 34 (V 35 (M0 (-1) 45))))))))))) (l (C (-4) (M0 (-1) 2)))) (b 178 (l (C (-1) (M (-1) 10 (M (-2) 21 (V 39 (M (-1) 48 (M0 (-2) 51))))))) (l (C (-4) (v 16))))) (b 181 (b 180 (l (C (-1) (M (-1) 12 (M (-1) 16 (V 20 (M0 (-1) 51)))))) (l (C (-1) (V 3 (V 5 (M (-1) 8 (v 9))))))) (b 182 (l (C (-1) (M (-3) 2 (V 3 (M (-1) 4 (M (-1) 5 (V 7 (V 9 (M (-1) 19 (V 33 (M 2 34 (M (-1) 39 (v 46))))))))))))) (b 183 (l (V 2 (M (-1) 3 (M (-1) 21 (M (-2) 23 (v 24)))))) (l (V 2 (M (-1) 3 (M (-2) 21 (M (-2) 23 (M0 2 24))))))))))) (b 192 (b 188 (b 186 (b 185 (l (M (-1) 21 (v 24))) (l (M (-1) 0 (V 2 (V 5 (M (-1) 7 (V 17 (M (-1) 31 (M (-1) 34 (v 42)))))))))) (b 187 (l (M (-1) 0 (M 2 2 (M 2 5 (V 17 (V 25 (M (-2) 34 (V 35 (V 42 (M0 (-1) 45)))))))))) (l (C (-1) (M 2 0 (M (-3) 2 (M (-2) 5 (M (-2) 25 (M (-2) 37 (V 46 (M (-1) 49 (M0 (-1) 51)))))))))))) (b 190 (b 189 (l (V 15 (V 36 (M0 (-1) 45)))) (l (C (-1) (v 37)))) (b 191 (l (V 0 (V 5 (M (-1) 9 (M (-1) 17 (V 25 (M (-2) 34 (V 35 (V 37 (V 38 (V 42 (M0 (-1) 45)))))))))))) (l (C (-3) (v 7)))))) (b 196 (b 194 (b 193 (l (C (-2) (M (-2) 2 (M (-1) 5 (M (-1) 37 (M (-1) 48 (M0 (-2) 51))))))) (l (C (-2) (M (-1) 0 (M (-1) 2 (V 17 (M (-2) 25 (M (-1) 31 (M (-1) 34 (v 42)))))))))) (b 195 (l (C (-1) (v 18))) (l (C (-1) (V 5 (M0 (-1) 15)))))) (b 198 (b 197 (l (M (-1) 2 (M (-1) 5 (M (-1) 48 (M0 (-2) 51))))) (l (V 5 (M (-1) 14 (V 32 (M0 (-2) 37)))))) (b 199 (l (M 2 2 (V 5 (M (-1) 9 (M 2 25 (M 2 35 (v 37))))))) (b 200 (l (C 2 (M0 (-1) 21))) (l (C (-2) (v 5)))))))))) (b 234 (b 217 (b 209 (b 205 (b 203 (b 202 (l (V 2 (M (-1) 7 (V 9 (M 2 29 (V 32 (M (-1) 34 (M (-4) 37 (M (-4) 40 (v 43)))))))))) (l (C (-1) (M (-2) 0 (V 2 (M (-1) 3 (M (-1) 23 (M (-2) 37 (M (-1) 38 (M (-1) 48 (V 49 (M0 (-2) 51)))))))))))) (b 204 (l (C 2 (M0 (-1) 5))) (l (M (-1) 5 (V 8 (V 9 (V 14 (M (-2) 32 (M0 2 37))))))))) (b 207 (b 206 (l (C (-1) (M (-1) 7 (M (-2) 25 (M (-1) 34 (M (-1) 51 (v 52))))))) (l (V 2 (V 5 (V 7 (V 9 (V 18 (M (-1) 34 (M0 (-1) 45))))))))) (b 208 (l (M (-2) 0 (V 2 (V 3 (V 7 (V 9 (M (-2) 30 (M 2 37 (v 49))))))))) (l (C (-3) (M (-1) 2 (v 21))))))) (b 213 (b 211 (b 210 (l (M (-2) 0 (V 2 (V 9 (M (-9) 37 (M (-2) 38 (V 39 (M (-4) 40 (V 43 (M (-2) 48 (V 49 (M0 (-4) 51)))))))))))) (l (C (-1) (M (-4) 0 (M 2 2 (M 2 9 (M (-14) 37 (M (-4) 38 (M 2 39 (M (-4) 40 (V 43 (M (-4) 48 (M 2 49 (M0 (-8) 51)))))))))))))) (b 212 (l (C (-2) (M (-6) 0 (M 3 2 (M 3 9 (M (-19) 37 (M (-6) 38 (M 3 39 (M (-4) 40 (V 43 (M (-6) 48 (M 3 49 (M0 (-12) 51))))))))))))) (l (C 3 (M0 (-1) 34))))) (b 215 (b 214 (l (C (-2) (M (-2) 9 (M 2 17 (M (-1) 25 (V 32 (V 35 (M 2 37 (V 38 (M0 (-1) 49)))))))))) (l (C (-4) (M (-2) 9 (M 2 17 (M (-2) 25 (M 2 32 (M 2 35 (M 2 37 (V 38 (M0 (-1) 49))))))))))) (b 216 (l (C (-2) (V 2 (V 5 (M (-1) 7 (M 2 20 (M (-1) 30 (M (-1) 34 (v 48))))))))) (l (C 10 (M0 (-1) 38))))))) (b 225 (b 221 (b 219 (b 218 (l (V 0 (M (-1) 17 (M (-4) 21 (V 25 (M 3 37 (v 38))))))) (l (C (-3) (v 41)))) (b 220 (l (C 6 (M0 (-1) 38))) (l (C (-1) (M (-1) 8 (M0 (-1) 23)))))) (b 223 (b 222 (l (C (-4) (M (-2) 0 (M (-1) 7 (M (-6) 37 (M (-2) 38 (M 2 39 (V 45 (M (-1) 46 (M (-3) 48 (V 49 (M0 (-6) 51)))))))))))) (l (C (-6) (M (-2) 2 (M (-2) 7 (M (-4) 37 (M (-1) 38 (M 2 39 (M 2 45 (M (-2) 46 (M (-2) 48 (M0 (-4) 51)))))))))))) (b 224 (l (M 2 0 (M (-3) 2 (M (-2) 5 (V 20 (M (-2) 37 (V 39 (V 45 (M (-1) 46 (M (-1) 48 (M (-1) 49 (M (-1) 51 (M0 (-1) 52))))))))))))) (l (V 0 (M (-1) 2 (V 3 (M (-1) 5 (M (-1) 7 (M (-1) 17 (M (-1) 31 (V 34 (M 2 37 (V 38 (v 45))))))))))))))) (b 229 (b 227 (b 226 (l (C (-5) (M0 (-1) 2))) (l (C 1 (M (-1) 2 (V 3 (M (-2) 5 (M 2 9 (M (-3) 22 (M (-1) 32 (M (-7) 37 (M (-2) 38 (M 2 39 (M (-3) 48 (M0 (-7) 51)))))))))))))) (b 228 (l (C (-1) (M (-1) 2 (M (-2) 22 (M (-1) 37 (V 39 (V 45 (M (-2) 46 (M0 (-1) 51))))))))) (l (C (-1) (M (-2) 0 (M 2 2 (V 5 (M (-1) 22 (M (-1) 23 (V 37 (v 49))))))))))) (b 231 (b 230 (l (C (-14) (v 45))) (l (C (-1) (M 2 0 (M (-2) 2 (V 3 (M (-1) 8 (V 32 (V 37 (V 38 (M0 (-1) 49))))))))))) (b 232 (l (C (-6) (v 34))) (b 233 (l (C (-2) (M 2 0 (M (-3) 2 (M (-1) 5 (M (-1) 10 (M 2 37 (V 38 (M0 (-1) 49))))))))) (l (C (-1) (M (-4) 0 (M 2 2 (M (-1) 18 (M (-1) 27 (M (-1) 32 (M (-8) 37 (M (-3) 38 (M 2 39 (M (-4) 48 (M 2 49 (M0 (-8) 51))))))))))))))))))) (b 251 (b 242 (b 238 (b 236 (b 235 (l (C (-8) (v 34))) (l (C (-9) (v 35)))) (b 237 (l (C 6 (V 22 (M (-1) 34 (v 51))))) (l (C (-7) (V 16 (V 22 (v 51))))))) (b 240 (b 239 (l (M (-3) 0 (M 2 2 (V 4 (V 5 (V 17 (M 3 21 (M (-2) 25 (M (-1) 32 (M (-1) 34 (M (-1) 37 (M (-1) 38 (v 49))))))))))))) (l (M 4 3 (V 21 (v 44))))) (b 241 (l (M (-1) 31 (v 42))) (l (C 1 (M 4 3 (V 21 (M (-1) 32 (v 44))))))))) (b 246 (b 244 (b 243 (l (V 2 (M (-1) 32 (V 37 (v 40))))) (l (C (-2) (M (-1) 21 (v 38))))) (b 245 (l (M (-2) 21 (v 23))) (l (C (-1) (v 21))))) (b 248 (b 247 (l (V 22 (M (-1) 34 (v 51)))) (l (C (-1) (M0 (-1) 22)))) (b 249 (l (C (-1) (M 2 16 (M (-1) 26 (v 51))))) (b 250 (l (M (-2) 16 (V 22 (V 26 (v 34))))) (l (V 20 (M (-1) 26 (M (-2) 30 (M (-1) 34 (V 48 (v 51)))))))))))) (b 259 (b 255 (b 253 (b 252 (l (M 2 2 (M (-2) 37 (M (-2) 40 (v 43))))) (l (C 2 (M (-2) 16 (M 3 22 (v 26)))))) (b 254 (l (V 2 (M 3 3 (M (-3) 21 (V 32 (M (-4) 37 (M (-4) 40 (M0 2 43)))))))) (l (M0 (-1) 31)))) (b 257 (b 256 (l (C (-1) (M 4 3 (M 2 21 (v 44))))) (l (C (-2) (M 4 3 (M 3 21 (v 44)))))) (b 258 (l (C (-2) (V 9 (v 37)))) (l (C (-1) (M (-1) 5 (M (-1) 7 (M (-1) 9 (M (-3) 37 (V 44 (v 45))))))))))) (b 263 (b 261 (b 260 (l (C (-1) (M (-1) 7 (V 34 (v 45))))) (l (V 22 (V 26 (M (-1) 34 (v 51)))))) (b 262 (l (M 2 7 (V 15 (V 33 (M (-1) 45 (M0 (-1) 50)))))) (l (M (-1) 5 (V 7 (M 2 15 (v 33))))))) (b 265 (b 264 (l (V 22 (M0 (-1) 26))) (l (C (-1) (V 2 (V 5 (V 32 (V 48 (M0 2 51)))))))) (b 266 (l (C (-1) (M (-1) 12 (V 36 (v 37))))) (b 267 (l (M (-1) 16 (M (-2) 22 (M (-1) 26 (v 48))))) (l (C (-2) (v 51))))))))))))
private def clauses :DB:=let p:=packedRow (readClause 10 6);(b 294 (b 147 (b 73 (b 36 (p 0 36 4 0xffffeeeeeeeeeeeeeeeeddddddddccccbba8 0xc6038807080e001fc07e01f407c01ec07a01e407801dc07601d407401cc07201c407001f80f807a03c01d80e807203801f01e01d01c01e038070181) (p 36 37 5 0x1084210842107bdef7bdef7bdef7bdef7bdef7bdef7bdef 0xc801c701c601c501c401c301c201c101c001fe03f807e80fc01f603e807c80f801ee03d807a80f401e603c807880f001de03b807680ec01d603a807480e801ce039807280e401)) (b 110 (p 73 37 5 0x18c42108421084210842108421084210842108421084210 0xef6e02ed6c02eb01ea01e901e801e701e601e501e401e301e201e101e001df01de01dd01dc01db01da01d901d801d701d601d501d401d301d201d101d001cf01ce01cd01cc01cb01ca01c901) (p 110 37 8 0xce50505047aa7d6b358f7d7d8f2362866ba17d7d35c586233e352323282818181818181818 0x19ccea29106bb55a6cf65a751e7b79bb4de6d33994ae3116844b671378a2f5366306844466d358a2f536630684446692b8a2f53663068444628fb779c4ce617c07cce431084c79ae9b4ba3cf6f3769b4ce63188b4224b3199441968d799ac622d1481c22031b984b54e89799bc5a150981c062f2e65b1542ed0b964a99aa9439f4f67136984ae330a84c063f28882552231168a42a130481c22031b93c5620a94b9c4622d148540e11018dc9a20a74ca24f6f337994c70d1885c26111f9248a160f204ec050e65168542607018ac423cd747c0516873dbcdf2330a84c223b1c8dc5a20a746bccde31168445e331a884259aad4ba3de66d188b452150981c0647188b45220cb559ede66b1485426111b894412a91188b45215098240e11018dc295e9742a0c2e1f106bb3d7a9b4aa4516873799462290a8240e0d8604406570e5ea760289328c45a170981c1b0c018ec295e9707842651a8579bc0360caf42985e01703821941e04638003fff8fe0184f87f7e0184fd7c02fb7a02f97802f77602f57402f37202f17002))) (b 220 (b 183 (p 147 36 8 0xa17d7d62597498bcaa986b28283e47bc86863e5998868650e05947bc6223a1b38f863535 0x69f4bb048d62ab51a7516ed749b4ce633081422475eaec2592bd50a75d23f1e8d4620d1bae56d7a9b328fc6e351281dfa0d7f0dd693a651d8dc662503bf5fc2b559938dba1303bf68cde13a4c79af013ebbce26730bf40a1119abd663cd74aa4516ef3899cc233158240a1121ac479aecf5ea55228b779bcce65308cc560903bf41a1129ab521aecf5ea552301459bcca310481dfa0d08bf896131e6ba5e027d76bacda6732984aefd06844863cd776ba4da6730c34ae05088bfb96fa7804faf9feff84d5092e323905fa1b3c1688c360708bfc3e670988c79aecf5ea5dda6f3699cca612b8cc1b0c08bfca6873384c79ae97769b4ce612b9dc0a111d99479af0176ba4da673096492e103bf07614af4ba2452ff0da935ddae93699cae058609cca3cd767af5167d37994c2577c83618110190d42931e6b9fde6ed749b4ce571781c063b419947a02ed749b4ce612c95c92e1038ed39aea57d9b4ae2b7f08d32834884b3d7a974aa4516ed379b4ce653095c620903bf41a117f18d2a90ad4d994ae077ed184e88873a8c42e117f07d0a830967af52e7976ba4de6d33994c25703bf41b0c0894d01aeed749b4ce5703bf6182b3e84afc1e61328b4ae211e6bb351e893dbacda673295c1a47399947677108f35d9ecd54a751e7b749c4da673295c9e77238a441aecd58a3cf6e93699cc257088fcca472b6bac5daeb3699cca612b834223b3c1186c0e110b92c5d328d7985) (p 183 37 9 0xbc6b9ad9c7474a3c6a6211bc9ae592cb5cfa5086bc8e87431410463e1f1f4c4623a435e4e03a3ca08ce 0x1a9d3690cf5ea15d26f339947e3b6d8d4662506e41fed829c9d371f488f35d96ad42bb4da6730b7c7e3b6c8d46625bdd1dfe5f946bacddae93699cca570b8545f274ca4425aecf65af52eed749bcce6530b7c622d12dec1b472dc9334da4971904662303e41fe0319c745a90d76ab4d568576ba4da673095c92e36f8fc76d91a8cc46ff7e19e32fabd4e9947e3b6c8d4660d02bfdf8031fc51fef5470185e22a75976ba4da672b82c122b8648d1c1f0b7f8b521aed569a7d0aed3699cc25724b8dbe3f1db646a3311815fefc35c1e0709166ab4d7aa142bb4da6124b8dbe3f6c8d4662306bfdf85f82c0d219e6f328ec6e2513c054e90ed749b4ce57bd09df6a77ea433d7a9d42bb4de6d3399492e36fb64622d11836f4fc2fbe2f536631f8ec6e35198941b7a7f8dde126890b84c0eff0188ddeeb6baad3daad367a95368f7da15eaed749bcda6731984aee36fb64662302bf8eeef55a7cca3cbd51a75f6ed3699cc25771b75b2391388c2e1307bf5d4de35bb53e3ccf51a6d16ed749bcce6319ba5cd7a9d328fc6e351281dfa0d19b9274ca3b1b8cc562503bf4569f098f33d7aa34ba2d0aed749bcda6732984ae3f1db6c6a33158940efd06b60e6e16f5a83dbadab955bed161b6c5cacd56fb4586daad2a3459acce33188ac461b03d1c6ed15571b7c461903805fb4715b3d1692a74ca24de3313d1856cca94ba1ce23318854e70ca33f866cb63aed5616d76ab4d9eb156a750aed749bcda6731984a2e36fb64562300814227764aed56c2d76ab4d9e9d4ca350af3769bcda6731b8dbed91588c0205a31ad76ab588b35daad367a750aed379b4ce6330b8dbed91588c0205a318d8a9eab51a2ddae93395c9a05088cd76ab4bacb5daad367aad3a8576ba4de6d3398cc2e36fb64562300814226b5faed4e9b4867b1d3e9d4ba15d26f3398cc2e51f8edb6371a8cc560106b9a8c7353a6d219ebd42ba4de673297cbae72d8d4662b12bf41a05a316)) (b 257 (p 220 37 9 0x867d9aca06b749647cd7673a542a1358f95504869ad0c86629acd6744c0b19cc543284fa8f238b1e435 0x1e026cc65724b8dbe3b6c8cc46077f80c777f586ab4d9ebd53a2d0aed3699cca5724b8dbe3f1db646a331181c1aff019befb4b1654becde6330b7c4afc17de6eeb0fb318cc22ff11dd696b0fb31b7c662508bfdf82fb9d6dc67ba9a435daad367af56ead4da15da6f3699cca61038368c0333dc521664971b7c33460189e26b323589868e1badd3e7f37598f34d7aa942bb5d26d3398cc3916f8cc4a0d7f80cbf6b4cc7459aed569aadd26730b94ae4971b7c622d1181c22032dd9eb74fa1a8ede931e67ab53a8540bb4de6d33994c24971b7c46070199ed74fb6c7d263cad769b4ce6330b95bf7b08bf08f6957a4c263cd74bba4ce612d8cc4b7b08bfc0647b2c7af5569b3195ef60d860445f1323a4ac4c2110dd7dfb1d16a4b5da6ab53ba4de673095c622dbd8449763afd6e9ea37f8b479a6bd53a6d0a81769bcda673298492e36f88c0e0d8600ce761add3c59aad35ea6d0aed749b4ce633097cbae524b8dbe351988ef60d863fdf877aea6d263cd5549c4c23308bfc5f59ab5da6cc63f1db646a3307dedfefc1dd52ed3a631f8edb235198941f7b7fbf0774f9facea1aad354bb5d2713699cc6616f8cc4b7b08bfdf857a6d2b5ddae93699cca497188c5f49a36bbb5d26d3399492e3118be89aeed749b4ce6524b8c8223018ce873756a4af5569d37994ae311681c1a110190e8264ad8604e6ead4884b5d9ebd4ea5dda6f3699cca612b8c45a0706844065b9fcde36a71e6ab4d528576ba4de6d3398cc23312dea8eff2bcf625aaa737994ae4971b7c622d11bf0773b9bc6d4daad34fa15d26f33984662586519fe479c50bb4da4971b7c622d11de822fc1bcdc257a9d4b9bcca617396c622d12834063f9ac4b3d367119bfc3f30811186c26131e6bb3d7a9742bb5d26f3699cca612b8fc76db1a8cc4a0706bfc06d835c4d663c61cb05) (p 257 37 9 0x7d162a87c5047a3c6a473e88d548f598d542f20d4e9310d1f3c87d283e9f4d6e97498a511623a19788f 0x1c0c78c23f1db646a331588c3a05788dc195e612584e1ead488f35d9ebd4aa45166f32984622d04836f44b482cb840f7aa306d20b2e36e84ef5466f08d20b2e36f8fc76db1a8cc561f03dea8cf11fa4165c6df1f8edb235198ac4607bd519e23fe42cb8dbe030bf12b4e26f2c924061f1e6bc05daeb3699cca612b8340a111bf00ec720f1e6bb3d7a9548c0516ef33994c23304dec1a117f92d260f1e6bac51f013dbbce2671981422ff1fa4479aecf5ea55228b779bcce65308cc120dbd045fe4fde5696492fc0b84c463cd74bc05daeb3699cca612b8cc1a117f91e9ef32f99479a2cd4fa4602ed379b4ce633095c92e36eb6472230980dbc6b91a302f77b7d3e0eb67b2f85b55a6cf66af562ab50a15da6f3699cc6612b925c6df1f8d4461906845f88bdce9cbd9ecd56a85dae9379b4ce65299440643d3e8f075ba7e1cbdaad367b357aa14ea15da6f3699cca6127b7c7e35038368e033bed75e16994298437b3c1d3f559ebd58a751a8579bb5d26f3699cca576f8fc6a250681422fc35ec75a16994198437a9d3e0e4f872f6ab4d9ecb5ea853a8f42bd5da6f3699ccadf1f8edb235188b44a0706bf107a5a56bb0d3eed3699cca576f8940637d1d3f0b9ed569994c24f6f8968efc1be83b5d26d3398cae53bdd1dfe2fc1d5e9f9d2367af5629d42bb5d26f3699cca612bb7c7e35bd8368e0333e6e9f338dc5df646d569b3d629b42bb5d26f3699cc6612bb7db3477e19f30c65724b8dbe1903d1df82bcbe4f1f8b71e142daad35bab5328b42bb4da673198492e36f8fc76d91a8cc477ba33fdf883cae4f1f8badb8c8d9ebd5bab5368b42bb4de6d3398cc23f1db646a33bd83422ff019ef238eb345994c2570fe36f562fb76ba4da672b8c45a070880c77779dc6b55a6cf4fa6d1685749bcce63308cc4a05a33fca789a5e135d62633095c92e36f88c0f46018f)))) (b 441 (b 367 (b 330 (p 294 36 9 0x28410468f2c8b058c511acd1e591f35c7c233a23d9cbc1aa198ac511c1208358235c8e74433c9d2ce 0x7d395c02b4c657bd43047f3f1f7fa72b2ffeb459ecd5eac55a9f43a14de6d3195c7e35198ac2a1306bc4e7f83b6d83fe7e3efc0ac47e3b6c8d4662b118740af11ffd7dd5649719041e0d0289fe182af4b84fd8b2e32084d4e5f0568b353e9548a2cde6d2b92c662b0f8243b7a86044afd0b55583fb63cd758a55228b7599cca61198ac3e090e836f41127fafcfd39569afd62ad4c98e1a5725814223ff4f9b55a6bf58a6506f113f941d82af4b92c37e2d76ab4d82974aa45168741bacce65198ac2a1304836f4117897fc3df075fa64961bee8fac41fd3e3cafae3cab8098cc2e103c3067d3e3cafae3cab8098cc25771b74270c6f0fd4fd7498f2add2673095c92e36f8fc76db1a8cc561f00815e25be9cafae3c633095c92e36f8fc76d91a8cc562300c31e253ec57a0cc2f10ba9faa931e56c05da6d339843e1d0284476a7498f255228b42ba4de67308fc76db1a8cc1205773fde257538f255228b41ba4ce611f8edb2351988c121d02c31fef12b03dedfa0fdde9d365f1e67b357aab50a15da6f3699cc6612b8fc76db1a8cc5607bd835e273e7f1f4f015897c799aa1769b4ce633095c92e36f8fc76d91c8d4662b1181de273e85aaac56fe0bf3f8fbba7a64799ebd559bcce633095dc6df1f8edb635188943e07bd835e2fe39f3f8f4f80ac5315a83769b4ce632bb8dbe3f1db6472351181de25fe6ac2ae02570380c3fc795a44796aab8098cc2597081c67c7958f2d5570131984b2e36e84ef6de1df1f76b31e6baf5570142ba4ce6330b8dbe3f1db6c6a331587c0f7b06bc4d7c7a7a4479579780bb4da6731985c6df1f8edb2391a8cc562303dede26781abc79aecf5ea15da6f3699cca612b8fc76db1a8cc560d7896) (p 330 37 9 0x502c11cb23a35aa9f6b35e319643a432618c6b432f05880359895058813a58ac55e2f0b05062bc99cbc 0x68b1018854277a39bf84602795101ecf308c07430462083188b43e1d7887f96ac831887c0f0c78bf84e087e5ed304990bab21dc243208c42a1d7f00dc42ff9f8fbdaeb176bacda673295dba1f098741a036f12fe7e3efa7b55a6b151a55228b76bacda6732925c6df198ac3e0903834220337fcfc7ded76ab4d16837cb8c8adf1288c3f7b08bc5f84fed83b5d628f3dbbce26731c34661f07bf43a0575045fe5303a9281a0a4a922459d234862168520a826078127eaf47513c0efcbe2f7a92889ae6797a809de388ce2580a7502247030660f83a7f85c79ae7d779c4ce6186894477b0e844063b098f35d2e7d76bacda6732984ae0706844064302a9288a3c6b92a48916778e2338c22c9c2118120383a7e13d5a6449708c45a290a84c0e031782c79ae9548a3d167b308cc137a08bfc7743498f35d56ed759b4ce653095c92e36e84c0e0d01b78a7f3ef9fc2426044448711c4510c410cc21054ff00c6620e121904622d148543a03710bc41ba31168a42a130e80dbc2b01bf29fa9284a0e6b9623e9de388ce1280e0880643013ca4290611af6861f82300a7a97a12829ae6899a5593e4b8fa768de368ce309c66f84a1183203a180199fe67f4884c1daeb14aa451687779c4ce597090c66290a8240e1d01b88cff33f84c1e22d758a1dde7133965c6dd19894461509bfdf8572989d2221096bb459ec55ea5d166f34994c2311681c1a032bf2c1e22d767af562ef3899cca6119894460706845fefc29f2ca691106bb3d7a8b779bcce65308c45a251181c1a0329801ff794ad11c4101d7b11ff797bead239040f7b1197d2213076bb459ab14fa5ddaeb379b4ce652b81c1ae80195fa72b88ab425aecf5eab52e9548a2dda6f3699cc6612b8c45a0903834066b56a4425aed167b157a974aa45166f34994c231168241b7a0896fe7e3efc3d5a90d767af5629548a2cde65188b4120dbd14)) (b 404 (p 367 37 9 0x2c160d46a3e1188c343047af18c8f63319f09e1d13a18da6d2f0613e6d391150c133908e6259b90b058 0x32d99441e61315883ce1a13108f405e6f90b8e46e2d107985c6a2d1488425e61b1080c301e1f108603c0e080b062ae499fe135783c163cd758a55228b198240e117f80c7e15825ed478d7264952448b3a4671850d0cc2b02405044961735ccf2f495244ef1c467434550cc2b07c09074053a8112783c163cd758a55228b3e8cc56097ede8223f0bc26a2a226b9aa699de388ce86866128460f82abd83a0893c2efcbe2ab9ae589da368ce2b896249c2208661583a019c44f0ac12a7a0e8f1464c92a48916769d6338ca308661583e0480e0e81a08806630ac12f6a0e8f1ae4c9167c84a1183ebd83a088fc2d04be2f792e170a4126a9a65f9624b87c1f04aae839ae5892a48916439de388ce2c8967088619856128460a8120383a711ac1f04bbeab9ae58956768da338ae259c2208661580e0ea18019c45707c12f6a0e6b962439de388ce2c9c66e84a1183e0a8260e9fc7e15f96af076bb3d7ab1779c4ce65308cc56251181c1a117e14c2409af63984c1f04c02f4bbae9c22caa5efe99a5e96255942428da338c6259c66f87e1a8661584a1183e069f87f07c12ef9ae58956768da338ae259c66e84e0f82e0980e0ea180195c1f04c07009ae58956769d6368ce32896719be128460381a742180196c1f04c20abbfa5890a2587e1a866159f83707c1300bf6f09ae58956429da368ce2b9c66f87e1d9b21a8661584603a18788066b073f25f83c12aba926b99e5f97a5892e4a922459de388ce2586615812029d40896f960a251181ef50c0ffbd590edd18854277a863f8570f588f35d9ebd4aa4516ef3799cca61198ac120dbd13c1b04be2f7b0eab9ae6797a4b92a459de338ca258661581206af47516c19059264384e0a826bd08c14a2926438620a8e67f08) (p 404 37 8 0x236b6262477447982ca162595962473e3e352c2c35183e352c47474735474735233e2c1a47 0x37cbd3fc1f0781bfc5a90ed71b7db2ff7e0be0f03848b3b5c6df6cbfdf82b7da9dfa90ed71b7db37a7e0ac263d017abcde0fe0fbbd569f328f3eddae36cbf5d4de19a7c263ced74bf5b01f55a9d3e8b419942e12f376ba5c6fd86519fc4367a2d268c135faed56a74fa0c2e910979bb5d2e36fbf68cfe23b2576ab6179bb5c6df6cd1856bb55ac459dae36fb668c275daad2eb2ed74b8dbed913afd76a74da43a5cadb7351856a74da43a5cefda307d3e976091bb5d21b559938dfb466f06c7a02ef7ebf82eaf598f3bc26b11e77bf426ad4880bf5fc17e9e00b4284bb5d2fd8606d0e67098f3b42e651e7cc302683328f405dae97087d32834884bb5fafe0fa150612ed74bf6181f1084c7a02f30b9ccca3b3b88479d21f329dc8e5714883b43e652395bb5d617258bbcc1e733a8a441e6ed0d8a3eddef809964a8166721884263cf37687))) (b 515 (b 478 (p 441 37 8 0x74596baa6274986b6247aad7aa6bb38f6b5023a1747d62232c35237d74233e3e7d866b5962 0x3bbd3e6646ed74b8dbed9bd3fdf833d9e0e9faaf376ba5befc13ea74f8393e1cbdeaed6fb65f82fc1deeef4fa5ccdc7852385beddae971b7db2ff7e12f0757a7e748ddae96fdee8e2bcdd3e6646ed74b7db37aa3bfdf833bddde96e3c291c2df6ed74b8dbed9a33fdf843cae4f1f8badb8c8ddad9bdbfc5f76ed74b8dbed9bd519fefc15dfd61dae36fb65fe1fa7d0dc6a7599ec2e131e79bb5d2e36fb6618ff7e12e9f439fcde26e353accf617098f3cddae972b8dbed9bdc31fefc2fc9e26a75985d22131e79bb5d2e36fdee8f907fbf0975ba7cfe6eb31e76ba722df7f8beb74fa1cde26174984c79e6ed74b95c6dfbdc31fefc27daeb74fa1a8e3e931e76b95c6dfbdc31f83fb5d3edb1f498f3b5cadfbdbf05f6957a4c263ce9bdbfc471323a483ebf5ba7a8e3a2d498f3b5d2e571b7ef70c7fbf08f63afd6e9ea37f8b479dae36fc306761add3c59dae972b8dbf7b863fdf837a7cfd6750ed74b7ef6ff7e0ae82650c07d0e6ead4909cdd5a91097685e6b12ff07cde3713538f3b5d2e36fdea18ff7e0de6f1b5376ba5c6dfbd4328cff7e0ce6e12e70784c79dae97fb6036a7598f3b5d3960da9d362d488f3b5d2e36fd1f20ff7e0de4ea74d8b5223ced74b8dbed9a3bfdf83b538b521dae971b7db37a7fbf05f274ca4425dae96fdee8e278e8b521dae971b7db2ff7e0a) (p 478 37 8 0x2c2c352c2c112c746b595047628f47866b7d6b3e74472c352c353e472c233e356b86ce7474 0x7daebbd3c427d39586bc427ebf3f4e561a171f75de9e213f175de9e21306038f405daf109f4f8f2b53f5d263d0174b8e18f119f4e56a7eba4c79d2e36fc31e22fe9cafae3ce36fb6618f113a9d263d0174c31fef111a9c79d2d9863fde21fe3cad4e5f488f405dae9788af8fa7a7a9cbe911e80bb5d2e36fb66f6f11ff1e563d0171dedbc1fe7f1e9f4b5897c79dae971b7ef6f17f0ef9fc7d3ac4be3ced71b7db2f117f3f8fbba7ac5323ced71b7ef6f17f0df9fc7a7ac5323ced71b7db2f117f1e56911e80b8437c7a7a447b2f0176b8dbed9bdbc466a7488f3b5d37a7887e063cd97884e1ead488f5e82e917aa33c42690e3bd519e2174871b7ef5467886d21c6df6cdea8cf10f8f405daeb098f405e00f4983c7a02ef7f86d223cefbd3fc2e7b0b84c463d017abcddaff7e0bde67b2f85c26231e80bd5e6ed74bfdf83ba7d2e873371a9cf65f0b84c79f6f579bb5d2e36fb6618ff7e16f77b7d3e0eb67b2f85bb5c6df7e0cf4f83add3f0e5eed74b7ef7477f8c)) (b 552 (p 515 37 7 0x116a8dae2a06a8627cd567446b3ea3b26b5bab08e8236ab1ab546b08ac8ef9a91 0x33c03f2d5a18f17f05d59fce207f8fbddaeb6f05fc7deed75b8dbf7b78bf9f82bf1f7be5c6dfbdbc5f823567f82d25d2fdbd3aa18ff7888c0ea4a0274af4752187f9e2270176ba6f50c7886d5a7b497fbc02e131e76c3427bf569fcf6930982c7af70c7fbf066ad327083c163d7a7f84f7ead3f9ed2613058f38ef70c7fbf06fdf3f8483f7e7f3da4c42137b863f04e20de05efcfe7b4984c15c6dfbdc31f82f01a7ea4a127785c029ea12829da719be8608d5a90ff07f24fe131177b8dfefc11a4442120fe5a43bdfefc0bf2d2220ef09ab52212ed7f85e57115684bb42ead48bd03e1ead48bd04fe00f2b80bd43027f3f1f7e565ffd7887fe7e3efc0b65e21b5397c16f50c0bf401) (p 552 37 8 0x111010231a1a352c2c585844262358763e80764e44762c352c3e3a44582335111a62501a 0xc340fc00ff80e3f0dbd03c21e00bef8482c7a1afdbd3f82e3ced86de8268b0dbdbf826097b5943b57b3c4fe3f04615825ed478ed3ad7b3f84615825ed478f95ec3616825ef07a2c31fc0f07c12efaae769c2861c42307c12f6bc2ef9c6bda18789fc7e0bf95df0c78bf9f81b07c12fdbc2ef9da71af6861e27f1f83307c1300c2297bfa769d2719be7e0bc1f04bbe769c66ea181f07c13082aefe9f81b07c1300bf6f09da719be6ca18788bd16f50c7f04d5e92efbd3c42ead7a863f827ef566edea18fe0d835483bd7a3f82e0d55d483bd7a3c4360d825ef61d573bd7a3a845db7a8603cbddb7a863c42e2007107102cfe931084c163cf371b7e182be584c163ced71b7e1823107882)))))
private def wt :DB:=let p:=packedRow (readWeight 10 5 396);(b 354 (b 236 (b 177 (b 148 (p 119 29 8 0x119f1f1f27155f2d1d1634552d340c253f1d4a3b6211993f0d13160d0d 0x9541426026c14410184c6082c90f0c163c60b2040607d6446207f488c40e1d10850824d340b33ac204c672d0630c6949c2c7148b2a180f9a555050a241c6d14934c9281c628e3c5114514714c141a3892da48a079b64a72326a079051145249038418331ac61112092caaa828348224442aa222aa12109489488ccd4246643871225060c13904bc10f2a82a2d0a50f05030678c281e408280ca1e1416a03c210b0a3311221049414aa8284b20e505282) (p 148 29 8 0x66a4846632111119157c3e4c1922563f661f96221c56250d6a65516511 0x50a50504128a285c8d3421420de50233c7809095a1e1e0f1ebe1b1b12414178081192814a28030614f28284032851400900f0606203116396487c1611c18341333386324092603c241c65120e55505e42880c42124844890a22c52040c50d8f105998f8cc84272046318c680ca81042e6e480e32492903b40c884948232e4820ca16190514ccccd498263d485cc18306240f025520f0f1249360fc52943de28082528f2851ea28604f3de0e60685a25b40e328b20f163631b8b3a1b3aae11848c924a481ca0b0e910798186f0c7a419249520682618c30cc361b0c9186931c2e40c208c841186320c816600a18c12244890960592060f2a82)) (b 206 (p 177 29 8 0x4c3b17b2ef2b2b25910d19192e251b37796f672bbcc887593b2e252136 0x2151c32389126132120e108509909d18824aaa82d23011894830cc104c813c60d21232030414860d2141aa398619830150302a0958a94728a0c1cd1d783c02a780ac2150df3f0dc4c4914c9450389229229207114922903d812a8360d0b3a9092c1041208210cc6a182ca0b48890713248389248b44920f249b66b074aaaa0a11090cc8908824d8442d8626792672c7064592c4a212b0a4448cd53118d8cc8b3189482614a88919e31b198916631290489124949207808782449860316aa609c78c4e6cd98102183030225aa0f0b02c4243c202120b0121e2850246587de46598dd46111ba0f3840c65040c206a14c1ca30c0e7187301a422043048118c43121080b88cd46868888812248a48a490388a48a481d936e320f2099b31c1d884) (p 206 30 8 0x6d28283737135e843f4b3b42150f89107b90285f379c43111b0da1792219 0x2355ecf0cc6198c67886633c620bac92484c07f492484c07088888822e8e1248e150991c4c1c25838c982984cd0c66ccaaf86e134c303945e06e0d045b471b6020bab021a1111110445110427331363e0b23221220484441114444410921091050888850824aaa0a54160435518859d4b4960b2090410cd4118c16b20a70818ca081840d42985181cc6183837989034043c961824c81e30618c0cc50d0c3429b6d16c1d2140a2c228a19253ba8c3848441174444430906080884048061861881810414082102042010dc99098d58d94caa125505b554a0a50544183066302c069a498482082810420608118086822084420902108108508410882042c49229107ad5502))) (b 295 (b 265 (p 236 29 8 0xcd2fe4b7153155704da8281728832b1778b6e76a4a33174ec8cf28313f 0x543254a2542478b5685a1e4968f03c5af09618f09c32242432221104451104241074110269030c101091d4020404084c040814040820201210820143e9061852424a891208661849830830810420412818408695541429924925960ea4482521812314432440901a2810c1a20680c1b718208110f04118108508411083858204204204110208106180820a041081021081038685249a2483ea6a051a45a6930786c30a308443630c36186618c21609a1611044510c24c288382411cc42088411062f1c210d0230591518130082040603018209018121212a8a848c8c82622403008d80c0c1740c06048181806060181806030600180c160cae5a44e089c1230c30c1836060983080d9b310598f98cec4d82422390b9a1904c251072316048cd8cd4d989824a07820e20804083c307bc0e6061818079060c28c113c59e03e080920c30101300c183060430a0a14060c3a82830608185058788b2da6583fa13128a6501c230a11213a31204) (p 265 30 9 0xbc39099bc321f301802c3123834c0514e080d8ba04deceecf0cb5c33061711c3ae5 0x72516ce66633a6844855c20912211211089404859073cf1453de0613cf1ea0c30de501a1251070949220e80820a04108104081048401a80820a04108104081044401a1250380875d09e78340866318c38198410594151554084aa514be188b410c2e10e20e0cc630c6508c17ca04678f01212b43c3c1e3d7c3624f082103622040bc21604303101ac72c90fc2c2383081a0c60a860c1830306303120c0c60610a178c180c484c987c0fc0480d02885106c0d0120a228804c068f30361740d1440dc04c3d8680802d01b0144288512885106c06c7985100e8b802042004c022e6c81810506cdb80f8b97890c38638e0701c10c4f82c38bc99e705c32f5e4a085241e34d9075048150824485424a890a8601824603c06181448481e4818301422345b071040d0c1f04050a0b05160206852c01520b0d0804cc16048496018043c196014442d36db64b0782931981b0c21984165555505c8782848a8090ae5403240c0181218078065409c28391c824ae300509)) (b 324 (p 295 29 9 0xf4b83560511587dda1909900bcb43e85892976002a051808ce9a61c26161d4fc 0x95055e141e3c781022878f1e50183050817c14081e505e154320f03018781e0783d18120901e18079e0640e13187390831e87a9c877058476611440990c32813200c8c8641909600c0307803dcc0f01e078240540f03c181e041075cc15094d83c3309085a11821208440b831a91880433020c61820c3424070c0910081808004040540a0a140a0a01004328044108102202020828104204102024401a16d83c0a320884118213842f9a5a0811412c4e8a7ae8e9d748c2053a8f587f1680804140a050145a1d0743a3a1183a080e8280c468809e072070a21c360100e6c258397a1a02084704c6c1b10e43a1e1cd86c40200d85109a028a82fcec2a1e20a854bd31e540a8f11461b0761dbc478bb073bc4789e276129e20a954144a0b4f00507983a87b3cc1d43d8780ed3a80d81687d5a05a0b42d00fc1e05a28ada8f32d007e17584c349cbe2600c984e2709c272504c5a9826399349826103902612cb60e3de3c78279fe34f3c1a3cf1e09e7f859ef3cf1e1a05261002005020ca0a5b1800b0001009c07038380e0700403ae00adb0980147307802088168781e03c078f008034801004f03c801004008015101000a) (p 324 30 8 0x3e468a28666b0e372825571fe59b9682565527275bbdb67e17770d423413 0x826cc70c66a626122090a1218c20a0904d041ca05020450a14159021e1a1010d041e425224c80fd40a060de1e3c50c068c04c07e5502398c630e09084423b1010bd416409508d30c884889489c503852252241c90892303626524a463605889492074069a16c3c83468340f0d16c27270d10427340a050a0498368852a809a2922b215404128328a1473050c214254a3850d0204a8603180691212122448c244818c12243d0d49041424849024140490892599190d208490990c485105044c2428a2904442442244b0613b51044cc27a7208998484881222243425325481409a346c60906b0c0d090306789302424e128c3c7861380487dcc8283214b42968141010a0c80a5a143e3e2168fa02228a2813cf14f7850613cf1e30c379406a95505ddd54982428ea25c628d98c84494125051108908908844a02404c7bde10842c4d83)))) (b 471 (b 412 (b 383 (p 354 29 9 0x6e2b04dfc9a50885ae0d45850469c5807c3e260f070401b14186948b3522cb216 0x210941202c61863198c2090411858502484c862422882826123241fe7e1a185a1429181462055a3f4b0ac405284d141a1a626231316161075a5f114280814a013c7878f481020111041810104083e8d08860d68253b44e9cd6818320b08ba06a3721e956555050100120ac020800700c0c0606012270020e1008080703111001423605e2850a2bc51e7820947942e469a10a2841aab20b094524c1c079408cf1e024056878783c7af86c6c49e1044591919038746593219018f1903c3d18848030f06518444d32483d1b84d073110cc602452849072244c079112620722c8612144a39940e1080908220c2408222a0420b9a19a27608206e0dc09604100b00b0af064046023055023008c08c08c2102102301604108c0200384640830084100c106024489306061f2240487a30484131831b02463095304216804a4f0204500941c382850b482522ea43ea578c3091035186159021622503) (p 383 29 8 0xe210e0e0e0e0e0e16160e0e16180d0d0b6e5f7970668bdd610c23bd99 0xcb8696386647950e4c3920e383890e3438c8b161e185830e083818014f98d17e87e03e07d4079414501833c60328026140784240a20854a2fa83188ac0b90aa5008393c7bca0618a10a2a8106c879b94321833c3c4890c3d40107a04211220c61981318414a04160810240c6122424492048c069120c060c3f83c320f118320f024128c1911878237d06c3611890c8238c0b8c826080c5082907bc79e3f2b4a0df03086ccae12e5c7520840060cf024890909b82c126480c1820c243820f42808782940278f0f1f182811e3c0840208087)) (b 441 (p 412 29 8 0xe180e0ef91616450e840e0e0e0e0e0e162a0e0e0e16180e0e0e0e0ede 0x3981b476c2e8079a1b2982c0d9b218ec6d96c4f6a93767d34a34f9d341a1d12b0e0ad38e9cea9cdf25b45c56c157db0d7ad568b3d41f7e1af75da942e635abad61b3566fd52773cede07761dc87701db876c1d9368ab1d269b4a4d8075e1d70756e62a6b3a2d307441d0073c1cd86983866f218fcc217359748a411e8ccae4f2871cb6490874c89fb1d8) (p 441 30 7 0x7aa1d5ebb31d8108e1c3908e1c3870e1c390961c58b2a42cc70e 0x60a1c09abb87093fe1ee1abc2e938cdfc0e1b4d37dbeba2d7e873ddaece3a6f942e637bba2fe037bbbb95cee66610bcb50f1557b735e63fa87e81f906f1e4f207f00fbc3eb0f983e70f943df0dc8e3e08fc5c22f007bad82ee698adb366f1ae4b6b77b91d9fb7676d7705ec07ac1))) (b 530 (b 500 (p 471 29 8 0x3c1821180f0f450f0f2121210f0f840f0f33b1cc0f18210f0f450f2a4e 0x6606cf97c6250c365fec165a6cf80f2cf60b2a0e4e1c98d9ecf5b4bd4ce3e4a1c8c3911bbd23c84dbe81e406cf38f1f0e381c6bc7e438f8948a8556d3479c3d1e4e4ec6438c071638785968a2e2a6df03a9d2e8e337b7ea36230d8474d01b94aa7564f146bf6fb90e8877e25de76bb3bb0ced4010b987f751fafce9db130e230a160fd8ea8f0f0e1a1c2e15d9767620fd73e121c21abb86a1306eb41206ed76756028) (p 500 30 8 0x9c38212418561a42420f1a1a0f0f0f182e0f2a0f0f8421210f330f962a18 0x15506e8420f83871830991e8721d93182a087f5f54c6d47a087f4ba91fd103aa306bfa3d41102a9a381b305914e1b88fea2a64062a963d0e4f51a5049aa52769d3d7043fa6d10352603154880c5a307420e821d03fe2a7d0027afe933f0e77fe9d7f499e07240e726efdcd25df8fb47546ac6c9c3cc8a76706dfd0f37367e479b0733367dd62762e641cc4edf395ca0d9f589433e8ea74ba0ddeff6c32bf96fbdc49b6522)) (b 559 (p 530 29 8 0x9256c41838740f0e0f1824381a9c38607ea621560f0f9c1a4c184c2418 0x1794776320428c705813a85c991e8728b48a74a38118c1de1e1c2024d515b89c865611c61c8aa2b630777953a85c9983c7a1ca2885673756455b6131c629478b4c5175394f8108a848a31c16089d7b607281dac3b49b855a06d820759c9f1d222820b59a0815651c4d9806201c2024c4764d61d844a880dfd7d646307787d622d634ed3a790718798e821fd4c8a819471b20581cd94ed3a7f2087f59584718721b8658c1dde54ea172647a45caa1c9a386c070560eaf8e253c34ad2b2374308d783ae86ae0e06cc16e1b8ae314e38aa636c290b410febeadc102ab2374290ab183bb1c7d60da2aad098e30929ea723c7aaf043fa3d55142) (p 559 30 8 0x747e6a8892141a4c4c9c92381821a60f60249c4c0f0f0fb0389c0f6a6a21 0x162e308d0718ba4b4c47692a219257921891c2024c4766056a4d64a92608658a630777953a91a47886497f5562470809815a9351d645922438f89c821b6223f5a9351c4d91c1ff806479193a822037797a149985c561d8c1dda71c6447f4f1c87a4d5401c0ac870f61a3f4e9611c6425a935804754c57c8b20880df6146e896238913b8fd3a905811c0d9821fd758427c74901fd2f07fd17053bfe8ec00e31e8dd12c788daecb526a3aa2e98c6b043fb0dfc35f86d47a3b1c63a515437f535f6267f471c1798e63751c6c8d94f539568991e1b638229f5ecd94490c3a4e880cfbd07780eee197cd81a4b934c9d42e4c8f43946919c62b82de38c5d1aeb012d49ac105ae8c60eef2a750b9323d0e51323c36c64a1c4afdcc31d5a56993a85c991e8728c20a55726993a8bcd27aa025a9358215b8ceffa3)))))
private theorem chk119:chunk atoms clauses wt 108 396 119 200:=cS (by decide +kernel)
private theorem chk319:chunk atoms clauses wt 108 396 319 200:=cS (by decide +kernel)
private theorem chk519:chunk atoms clauses wt 108 396 519 70:=cS (by decide +kernel)
theorem cut {zH zQ zR zT zY za zb zd ze zF zg zg1 zh zi zk zl zm zo zs zU zv zX zy zyy zZz zzd:ℤ}
(h0:(ze>=0)) (h1:(ze<=1)) (h2:(zi>=0)) (h3:(zi<=ze)) (h4:(zb>=0)) (h5:(zb<=zi)) (h6:(zH>=0)) (h7:(zH<=(ze-zi))) (h8:(za>=0)) (h9:(zh>=(-zi))) (h10:((za+zh)=((2*zo)+zy))) (h12:(zm>=0)) (h13:(zm<=(2*(zo+(2*zg))))) (h14:(((2*((zm+1)/2))-(2*zi))<=zk)) (h16:(zy>=0)) (h17:(zy<=1)) (h18:(zF>=0)) (h19:(zF<=1)) (h20:(zzd>=0)) (h21:(zo=((2*zd)+zF))) (h22:(zQ=(zd+(2*zg1)))) (h25:(((((zo+zg)-za)-zR)-(((max 0 (((zo+(2*zg))-((zm+1)/2))-za))+1)/2))<=zQ)) (h26:((-((max (za+(3*zi)) (max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh)))+1))<=(4*zT))) (h28:(zg>=0)) (h30:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (zg1>0) then 1 else 0))))) (h31:((zl%2)=zF)) (h32:(zs>=0)) (h34:(((zT+zk)+(3*zi))>=0)) (h35:((4*zR)>=(((-(max (za+(3*zi)) (max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh))))-1)+ze))) (h37:(((((zo+zg)-za)-zR)-(((max 0 (((((zo+(2*zg))-((zm+1)/2))-za)-ze)+zi))+1)/2))<=zQ)) (h39:(zyy>=0)) (h41:((2*zX)=(((zk+(4*zH))-(2*za))-(4*zR)))) (h42:((2*zY)=((((zo+(2*zg))-zl)-(2*za))-(4*zR)))) (h43:(zU=((((zo+(2*zg))+zT)-za)-(2*zR)))) (h44:(zZz=((((zo+zg)+zyy)-za)-zR))) (h45:(((zX>=zY)\/(zX>=0))/\((zY>=zX)\/(zY>=0))/\((zX<=0)\/(zY<=0)))) (h46:(((zU>=zZz)\/(zU>=zY))/\((zZz>=zU)\/(zZz>=zY))/\((zY>=zU)\/(zY>=zZz)))) (h49:((zg1=0)\/(zzd=0))) (h51:(((ze>=(zF-(4*zzd)))\/(ze>=(4*(zg1-zzd))))/\(((zF-(4*zzd))>=ze)\/((zF-(4*zzd))>=(4*(zg1-zzd))))/\(((4*(zg1-zzd))>=ze)\/((4*(zg1-zzd))>=(zF-(4*zzd)))))) (h55:((zd+(2*zzd))>=(-zi))) (h56:(((ze+zo)+(2*zyy))>=0)) (h58:(zg=zg1)) (h59:(zy=zF)) (h60:(zl<=((2*zs)-zo))) (h62:((zs>0)->(zl=((2*zs)-zo)))) (h63:(zyy=zzd)) (h64:(((((((((15*zk)-(20*zs))+(3*za))+(6*zd))+(2*zo))-(za%2))+(50*zi))-(2*zb))>=0)) (h66:(((zg-zyy)%2)=0)) (h67:((zX%2)=0)) (h68:((zY%2)=0)) (h69:((zU%2)=0)) (h70:((zZz%2)=0)) (h71:(((zR-zT)%4)=0)) (h72:(((zg-zyy)-((zg-zyy)%4))<=zv)) (h79:((zU%4)=0)) (h80:(((((zg-zyy)-zZz)+zX)-(2*((zX/2)%2)))<=zv)) (h81:(((((zg-zyy)-zZz)+zY)-(2*((zY/2)%2)))<=zv)) (h82:(((zg-zyy)-(2*((zZz/2)%2)))<=zv))
 :0<=((((((0+(zk*3))+(zl*(-3)))+(za*1))+(zi*11))+(zyy*8))+(zv*4)):=by
 by_contra! bad
 let zdv0:ℤ:=((((za+ze)-zi)-zm)/2)
 let zdv1:ℤ:=((zm+1)/2)
 let zmm4:ℤ:=(max 0 (((zo+(2*zg))-((zm+1)/2))-za))
 let zdv5:ℤ:=(((max 0 (((zo+(2*zg))-((zm+1)/2))-za))+1)/2)
 let zmm6:ℤ:=(max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh))
 let zmm7:ℤ:=(max (za+(3*zi)) (max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh)))
 let zdv10:ℤ:=(zl/2)
 let zmm11:ℤ:=(max 0 (((((zo+(2*zg))-((zm+1)/2))-za)-ze)+zi))
 let zdv12:ℤ:=(((max 0 (((((zo+(2*zg))-((zm+1)/2))-za)-ze)+zi))+1)/2)
 let zdv13:ℤ:=(zh/4)
 let zdv14:ℤ:=(zo/2)
 let zdv15:ℤ:=(((za+(3*(ze-zi)))+1)/2)
 let zdv19:ℤ:=(za/2)
 let zdv20:ℤ:=((zg-zyy)/2)
 let zdv21:ℤ:=(zX/2)
 let zdv22:ℤ:=(zY/2)
 let zdv23:ℤ:=(zU/2)
 let zdv24:ℤ:=(zZz/2)
 let zdv25:ℤ:=((zR-zT)/4)
 let zdv26:ℤ:=((zg-zyy)/4)
 let zdv28:ℤ:=((zR-zT)/2)
 let zdv29:ℤ:=(((zR-zT)/2)/2)
 let zdv30:ℤ:=((zX/2)/2)
 let zdv31:ℤ:=(((zg-zyy)/2)/2)
 let zdv32:ℤ:=((zY/2)/2)
 let zdv34:ℤ:=((((zX/2)+(zY/2))+((zg-zyy)/2))/2)
 let zdv35:ℤ:=(zU/4)
 let zdv36:ℤ:=((zZz/2)/2)
 refine close atoms clauses wt 519 108 396 69 chk519 rfl (b 27 (b 13 (b 6 (b 3 (b 1 (l zH) (b 2 (l zQ) (l zR))) (b 4 (l zT) (b 5 (l zY) (l za)))) (b 9 (b 7 (l zb) (b 8 (l zd) (l zdv0))) (b 11 (b 10 (l zdv1) (l zdv10)) (b 12 (l zdv12) (l zdv13))))) (b 20 (b 16 (b 14 (l zdv14) (b 15 (l zdv15) (l zdv19))) (b 18 (b 17 (l zdv20) (l zdv21)) (b 19 (l zdv22) (l zdv23)))) (b 23 (b 21 (l zdv24) (b 22 (l zdv25) (l zdv26))) (b 25 (b 24 (l zdv28) (l zdv29)) (b 26 (l zdv30) (l zdv31)))))) (b 40 (b 33 (b 30 (b 28 (l zdv32) (b 29 (l zdv34) (l zdv35))) (b 31 (l zdv36) (b 32 (l zdv5) (l ze)))) (b 36 (b 34 (l zF) (b 35 (l zg) (l zg1))) (b 38 (b 37 (l zh) (l zi)) (b 39 (l zk) (l zl))))) (b 47 (b 43 (b 41 (l zm) (b 42 (l zmm11) (l zmm4))) (b 45 (b 44 (l zmm6) (l zmm7)) (b 46 (l zo) (l zs)))) (b 50 (b 48 (l zU) (b 49 (l zv) (l zX))) (b 52 (b 51 (l zy) (l zyy)) (b 53 (l zZz) (l zzd))))))) (Trace75.append chk319 (Trace75.append chk119 ?_))
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
 ·change 1+((-1)*ze)<0\/0<=(-1)*ze\/(-1)*zg1<0\/(-1)+(zF)<0\/False
  clear*-h30
  first | omega | grind only
 ·change 1+((-1)*ze)<0\/0<=(-1)*ze\/0<=(-1)+(zF)\/0<=(-1)*zg1\/False
  clear*-h30
  first | omega | grind only
 ·change 0<=(-1)*zs\/0<=zl+(zo+((-2)*zs))\/False
  clear*-h62
  first | omega | grind only
 ·change 0<=ze+((-1)*zF+(4*zzd))\/0<=ze+((-4)*zg1+(4*zzd))\/False
  clear*-h51
  first | omega | grind only
 ·change 0<=(-1)*zg1\/0<=(-1)*zzd\/False
  clear*-h49
  first | omega | grind only
 ·change 0<=zY+((-1)*zU)\/0<=zY+((-1)*zZz)\/False
  clear*-h46
  first | omega | grind only
 ·change 0<=zY\/0<=zY+((-1)*zX)\/False
  clear*-h45
  first | omega | grind only
 ·change 0<=(-1)*za+((-1)*zdv1+((-1)*ze+(2*zg+(zi+((-1)*zmm11+(zo))))))\/0<=(-1)*zmm11\/False
  clear * -
  first | omega | grind only
 ·change 0<=za+(3*zi+((-1)*zmm7))\/0<=zmm6+((-1)*zmm7)\/False
  clear * -
  first | omega | grind only
 ·change 0<=za+((-1)*zh+(2*zi+(2*zm+((-1)*zmm6))))\/0<=(-1)*ze+(4*zi+(4*zm+((-1)*zmm6)))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)*za+((-1)*zdv1+(2*zg+((-1)*zmm4+(zo))))\/0<=(-1)*zmm4\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)+((-1)*za+((-11)*zi+((-3)*zk+(3*zl+((-4)*zv+((-8)*zyy))))))\/False
  clear*-bad
  first | omega | grind only
 ·change 0<=2*zdv24+((-4)*zdv36+((-1)*zg+(zv+(zyy))))\/False
  clear*-h82
  first | omega | grind only
 ·change 0<=1+((-1)*zdv24+(2*zdv36))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)*zY+(2*zdv22+((-4)*zdv32+((-1)*zg+(zv+(zyy+(zZz))))))\/False
  clear*-h81
  first | omega | grind only
 ·change 0<=2*zdv21+((-4)*zdv30+((-1)*zg+(zv+((-1)*zX+(zyy+(zZz))))))\/False
  clear*-h80
  first | omega | grind only
 ·change 0<=4*zdv35+((-1)*zU)\/False
  clear*-h79
  first | omega | grind only
 ·change 0<=(-4)*zdv35+(zU)\/False
  clear * -
  first | omega | grind only
 ·change 0<=1+((-1)*zdv20+((-1)*zdv21+((-1)*zdv22+(2*zdv34))))\/False
  clear * -
  first | omega | grind only
 ·change 0<=zdv20+(zdv21+(zdv22+((-2)*zdv34)))\/False
  clear * -
  first | omega | grind only
 ·change 0<=1+((-1)*zdv22+(2*zdv32))\/False
  clear * -
  first | omega | grind only
 ·change 0<=zdv22+((-2)*zdv32)\/False
  clear * -
  first | omega | grind only
 ·change 0<=1+((-1)*zdv20+(2*zdv31))\/False
  clear * -
  first | omega | grind only
 ·change 0<=zdv20+((-2)*zdv31)\/False
  clear * -
  first | omega | grind only
 ·change 0<=1+((-1)*zdv21+(2*zdv30))\/False
  clear * -
  first | omega | grind only
 ·change 0<=zdv21+((-2)*zdv30)\/False
  clear * -
  first | omega | grind only
 ·change 0<=1+((-1)*zdv28+(2*zdv29))\/False
  clear * -
  first | omega | grind only
 ·change 0<=zdv28+((-2)*zdv29)\/False
  clear * -
  first | omega | grind only
 ·change 0<=1+((-1)*zR+(zT+(2*zdv28)))\/False
  clear * -
  first | omega | grind only
 ·change 0<=zR+((-1)*zT+((-2)*zdv28))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-4)*zdv26+(zv)\/False
  clear*-h72
  first | omega | grind only
 ·change 0<=3+(4*zdv26+((-1)*zg+(zyy)))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)*zR+(zT+(4*zdv25))\/False
  clear*-h71
  first | omega | grind only
 ·change 0<=zR+((-1)*zT+((-4)*zdv25))\/False
  clear * -
  first | omega | grind only
 ·change 0<=2*zdv24+((-1)*zZz)\/False
  clear*-h70
  first | omega | grind only
 ·change 0<=(-2)*zdv24+(zZz)\/False
  clear * -
  first | omega | grind only
 ·change 0<=2*zdv23+((-1)*zU)\/False
  clear*-h69
  first | omega | grind only
 ·change 0<=(-2)*zdv23+(zU)\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)*zY+(2*zdv22)\/False
  clear*-h68
  first | omega | grind only
 ·change 0<=zY+((-2)*zdv22)\/False
  clear * -
  first | omega | grind only
 ·change 0<=2*zdv21+((-1)*zX)\/False
  clear*-h67
  first | omega | grind only
 ·change 0<=(-2)*zdv21+(zX)\/False
  clear * -
  first | omega | grind only
 ·change 0<=2*zdv20+((-1)*zg+(zyy))\/False
  clear*-h66
  first | omega | grind only
 ·change 0<=(-2)*zdv20+(zg+((-1)*zyy))\/False
  clear * -
  first | omega | grind only
 ·change 0<=2*za+((-2)*zb+(6*zd+(2*zdv19+(50*zi+(15*zk+(2*zo+((-20)*zs)))))))\/False
  clear*-h64
  first | omega | grind only
 ·change 0<=1+((-1)*za+(2*zdv19))\/False
  clear * -
  first | omega | grind only
 ·change 0<=za+((-2)*zdv19)\/False
  clear * -
  first | omega | grind only
 ·change 0<=zyy+((-1)*zzd)\/False
  clear*-h63
  first | omega | grind only
 ·change 0<=(-1)*zyy+(zzd)\/False
  clear*-h63
  first | omega | grind only
 ·change 0<=(-1)*zl+((-1)*zo+(2*zs))\/False
  clear*-h60
  first | omega | grind only
 ·change 0<=(-1)*zF+(zy)\/False
  clear*-h59
  first | omega | grind only
 ·change 0<=zF+((-1)*zy)\/False
  clear*-h59
  first | omega | grind only
 ·change 0<=zg+((-1)*zg1)\/False
  clear*-h58
  first | omega | grind only
 ·change 0<=(-1)*zg+(zg1)\/False
  clear*-h58
  first | omega | grind only
 ·change 0<=(-1)*za+(2*zdv15+((-3)*ze+(3*zi)))\/False
  clear * -
  first | omega | grind only
 ·change 0<=1+(za+((-2)*zdv15+(3*ze+((-3)*zi))))\/False
  clear * -
  first | omega | grind only
 ·change 0<=ze+(zo+(2*zyy))\/False
  clear*-h56
  first | omega | grind only
 ·change 0<=zd+(zi+(2*zzd))\/False
  clear*-h55
  first | omega | grind only
 ·change 0<=1+(2*zdv14+((-1)*zo))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-2)*zdv14+(zo)\/False
  clear * -
  first | omega | grind only
 ·change 0<=3+(4*zdv13+((-1)*zh))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-4)*zdv13+(zh)\/False
  clear * -
  first | omega | grind only
 ·change 0<=zR+(za+((-1)*zg+((-1)*zo+((-1)*zyy+(zZz)))))\/False
  clear*-h44
  first | omega | grind only
 ·change 0<=(-1)*zR+((-1)*za+(zg+(zo+(zyy+((-1)*zZz)))))\/False
  clear*-h44
  first | omega | grind only
 ·change 0<=2*zR+((-1)*zT+(za+((-2)*zg+((-1)*zo+(zU)))))\/False
  clear*-h43
  first | omega | grind only
 ·change 0<=(-2)*zR+(zT+((-1)*za+(2*zg+(zo+((-1)*zU)))))\/False
  clear*-h43
  first | omega | grind only
 ·change 0<=4*zR+(2*zY+(2*za+((-2)*zg+(zl+((-1)*zo)))))\/False
  clear*-h42
  first | omega | grind only
 ·change 0<=(-4)*zR+((-2)*zY+((-2)*za+(2*zg+((-1)*zl+(zo)))))\/False
  clear*-h42
  first | omega | grind only
 ·change 0<=(-4)*zH+(4*zR+(2*za+((-1)*zk+(2*zX))))\/False
  clear*-h41
  first | omega | grind only
 ·change 0<=4*zH+((-4)*zR+((-2)*za+(zk+((-2)*zX))))\/False
  clear*-h41
  first | omega | grind only
 ·change 0<=zyy\/False
  clear*-h39
  first | omega | grind only
 ·change 0<=zQ+(zR+(za+(zdv12+((-1)*zg+((-1)*zo)))))\/False
  clear*-h37
  first | omega | grind only
 ·change 0<=1+((-2)*zdv12+(zmm11))\/False
  clear * -
  first | omega | grind only
 ·change 0<=za+(zdv1+(ze+((-2)*zg+((-1)*zi+(zmm11+((-1)*zo))))))\/False
  clear * -
  first | omega | grind only
 ·change 0<=1+(4*zR+((-1)*ze+(zmm7)))\/False
  clear*-h35
  first | omega | grind only
 ·change 0<=zT+(3*zi+(zk))\/False
  clear*-h34
  first | omega | grind only
 ·change 0<=zs\/False
  clear*-h32
  first | omega | grind only
 ·change 0<=(-2)*zdv10+((-1)*zF+(zl))\/False
  clear*-h31
  first | omega | grind only
 ·change 0<=2*zdv10+(zF+((-1)*zl))\/False
  clear*-h31
  first | omega | grind only
 ·change 0<=1+(2*zdv10+((-1)*zl))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-2)*zdv10+(zl)\/False
  clear * -
  first | omega | grind only
 ·change 0<=zg\/False
  clear*-h28
  first | omega | grind only
 ·change 0<=1+(4*zT+(zmm7))\/False
  clear*-h26
  first | omega | grind only
 ·change 0<=(-1)*zmm6+(zmm7)\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)*za+((-3)*zi+(zmm7))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)*za+(zh+((-2)*zi+((-2)*zm+(zmm6))))\/False
  clear * -
  first | omega | grind only
 ·change 0<=ze+((-4)*zi+((-4)*zm+(zmm6)))\/False
  clear * -
  first | omega | grind only
 ·change 0<=zQ+(zR+(za+(zdv5+((-1)*zg+((-1)*zo)))))\/False
  clear*-h25
  first | omega | grind only
 ·change 0<=2*zdv5+((-1)*zmm4)\/False
  clear * -
  first | omega | grind only
 ·change 0<=1+((-2)*zdv5+(zmm4))\/False
  clear * -
  first | omega | grind only
 ·change 0<=zmm4\/False
  clear * -
  first | omega | grind only
 ·change 0<=za+(zdv1+((-2)*zg+(zmm4+((-1)*zo))))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)*zQ+(zd+(2*zg1))\/False
  clear*-h22
  first | omega | grind only
 ·change 0<=(-2)*zd+((-1)*zF+(zo))\/False
  clear*-h21
  first | omega | grind only
 ·change 0<=2*zd+(zF+((-1)*zo))\/False
  clear*-h21
  first | omega | grind only
 ·change 0<=zzd\/False
  clear*-h20
  first | omega | grind only
 ·change 0<=1+((-1)*zF)\/False
  clear*-h19
  first | omega | grind only
 ·change 0<=zF\/False
  clear*-h18
  first | omega | grind only
 ·change 0<=1+((-1)*zy)\/False
  clear*-h17
  first | omega | grind only
 ·change 0<=zy\/False
  clear*-h16
  first | omega | grind only
 ·change 0<=(-2)*zdv1+(2*zi+(zk))\/False
  clear*-h14
  first | omega | grind only
 ·change 0<=2*zdv1+((-1)*zm)\/False
  clear * -
  first | omega | grind only
 ·change 0<=1+((-2)*zdv1+(zm))\/False
  clear * -
  first | omega | grind only
 ·change 0<=4*zg+((-1)*zm+(2*zo))\/False
  clear*-h13
  first | omega | grind only
 ·change 0<=zm\/False
  clear*-h12
  first | omega | grind only
 ·change 0<=1+((-1)*za+(2*zdv0+((-1)*ze+(zi+(zm)))))\/False
  clear * -
  first | omega | grind only
 ·change 0<=za+((-2)*zdv0+(ze+((-1)*zi+((-1)*zm))))\/False
  clear * -
  first | omega | grind only
 ·change 0<=za+(zh+((-2)*zo+((-1)*zy)))\/False
  clear*-h10
  first | omega | grind only
 ·change 0<=(-1)*za+((-1)*zh+(2*zo+(zy)))\/False
  clear*-h10
  first | omega | grind only
 ·change 0<=zh+(zi)\/False
  clear*-h9
  first | omega | grind only
 ·change 0<=za\/False
  clear*-h8
  first | omega | grind only
 ·change 0<=(-1)*zH+(ze+((-1)*zi))\/False
  clear*-h7
  first | omega | grind only
 ·change 0<=zH\/False
  clear*-h6
  first | omega | grind only
 ·change 0<=(-1)*zb+(zi)\/False
  clear*-h5
  first | omega | grind only
 ·change 0<=zb\/False
  clear*-h4
  first | omega | grind only
 ·change 0<=ze+((-1)*zi)\/False
  clear*-h3
  first | omega | grind only
 ·change 0<=zi\/False
  clear*-h2
  first | omega | grind only
 ·change 0<=1+((-1)*ze)\/False
  clear*-h1
  first | omega | grind only
 ·change 0<=ze\/False
  clear*-h0
  first | omega | grind only
end Bill80xuDghhb0
end ProximityPrize.SubmissionBinaryLower.ubP.Trace75
