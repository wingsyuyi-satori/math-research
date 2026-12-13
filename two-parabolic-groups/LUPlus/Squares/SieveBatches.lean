module

public import LUPlus.Squares.SieveDefs

@[expose] public section

/-!
# Kernel reductions for the 90 blocks of odd inputs

The last block ends at 18005 inclusive, three odd numbers past
the range needed. Splitting the reduction keeps each proof small.
-/
namespace LU.Squares.Sieve

set_option maxHeartbeats 10000000
set_option maxRecDepth 12000

private theorem block0 : batch 0 = true := by decide +kernel
private theorem block1 : batch 1 = true := by decide +kernel
private theorem block2 : batch 2 = true := by decide +kernel
private theorem block3 : batch 3 = true := by decide +kernel
private theorem block4 : batch 4 = true := by decide +kernel
private theorem block5 : batch 5 = true := by decide +kernel
private theorem block6 : batch 6 = true := by decide +kernel
private theorem block7 : batch 7 = true := by decide +kernel
private theorem block8 : batch 8 = true := by decide +kernel
private theorem block9 : batch 9 = true := by decide +kernel
private theorem block10 : batch 10 = true := by decide +kernel
private theorem block11 : batch 11 = true := by decide +kernel
private theorem block12 : batch 12 = true := by decide +kernel
private theorem block13 : batch 13 = true := by decide +kernel
private theorem block14 : batch 14 = true := by decide +kernel
private theorem block15 : batch 15 = true := by decide +kernel
private theorem block16 : batch 16 = true := by decide +kernel
private theorem block17 : batch 17 = true := by decide +kernel
private theorem block18 : batch 18 = true := by decide +kernel
private theorem block19 : batch 19 = true := by decide +kernel
private theorem block20 : batch 20 = true := by decide +kernel
private theorem block21 : batch 21 = true := by decide +kernel
private theorem block22 : batch 22 = true := by decide +kernel
private theorem block23 : batch 23 = true := by decide +kernel
private theorem block24 : batch 24 = true := by decide +kernel
private theorem block25 : batch 25 = true := by decide +kernel
private theorem block26 : batch 26 = true := by decide +kernel
private theorem block27 : batch 27 = true := by decide +kernel
private theorem block28 : batch 28 = true := by decide +kernel
private theorem block29 : batch 29 = true := by decide +kernel
private theorem block30 : batch 30 = true := by decide +kernel
private theorem block31 : batch 31 = true := by decide +kernel
private theorem block32 : batch 32 = true := by decide +kernel
private theorem block33 : batch 33 = true := by decide +kernel
private theorem block34 : batch 34 = true := by decide +kernel
private theorem block35 : batch 35 = true := by decide +kernel
private theorem block36 : batch 36 = true := by decide +kernel
private theorem block37 : batch 37 = true := by decide +kernel
private theorem block38 : batch 38 = true := by decide +kernel
private theorem block39 : batch 39 = true := by decide +kernel
private theorem block40 : batch 40 = true := by decide +kernel
private theorem block41 : batch 41 = true := by decide +kernel
private theorem block42 : batch 42 = true := by decide +kernel
private theorem block43 : batch 43 = true := by decide +kernel
private theorem block44 : batch 44 = true := by decide +kernel
private theorem block45 : batch 45 = true := by decide +kernel
private theorem block46 : batch 46 = true := by decide +kernel
private theorem block47 : batch 47 = true := by decide +kernel
private theorem block48 : batch 48 = true := by decide +kernel
private theorem block49 : batch 49 = true := by decide +kernel
private theorem block50 : batch 50 = true := by decide +kernel
private theorem block51 : batch 51 = true := by decide +kernel
private theorem block52 : batch 52 = true := by decide +kernel
private theorem block53 : batch 53 = true := by decide +kernel
private theorem block54 : batch 54 = true := by decide +kernel
private theorem block55 : batch 55 = true := by decide +kernel
private theorem block56 : batch 56 = true := by decide +kernel
private theorem block57 : batch 57 = true := by decide +kernel
private theorem block58 : batch 58 = true := by decide +kernel
private theorem block59 : batch 59 = true := by decide +kernel
private theorem block60 : batch 60 = true := by decide +kernel
private theorem block61 : batch 61 = true := by decide +kernel
private theorem block62 : batch 62 = true := by decide +kernel
private theorem block63 : batch 63 = true := by decide +kernel
private theorem block64 : batch 64 = true := by decide +kernel
private theorem block65 : batch 65 = true := by decide +kernel
private theorem block66 : batch 66 = true := by decide +kernel
private theorem block67 : batch 67 = true := by decide +kernel
private theorem block68 : batch 68 = true := by decide +kernel
private theorem block69 : batch 69 = true := by decide +kernel
private theorem block70 : batch 70 = true := by decide +kernel
private theorem block71 : batch 71 = true := by decide +kernel
private theorem block72 : batch 72 = true := by decide +kernel
private theorem block73 : batch 73 = true := by decide +kernel
private theorem block74 : batch 74 = true := by decide +kernel
private theorem block75 : batch 75 = true := by decide +kernel
private theorem block76 : batch 76 = true := by decide +kernel
private theorem block77 : batch 77 = true := by decide +kernel
private theorem block78 : batch 78 = true := by decide +kernel
private theorem block79 : batch 79 = true := by decide +kernel
private theorem block80 : batch 80 = true := by decide +kernel
private theorem block81 : batch 81 = true := by decide +kernel
private theorem block82 : batch 82 = true := by decide +kernel
private theorem block83 : batch 83 = true := by decide +kernel
private theorem block84 : batch 84 = true := by decide +kernel
private theorem block85 : batch 85 = true := by decide +kernel
private theorem block86 : batch 86 = true := by decide +kernel
private theorem block87 : batch 87 = true := by decide +kernel
private theorem block88 : batch 88 = true := by decide +kernel
private theorem block89 : batch 89 = true := by decide +kernel

theorem certified (i : ℕ) (hi : i < 90) : batch i = true := by
  rcases i with _|i
  · exact block0
  rcases i with _|i
  · exact block1
  rcases i with _|i
  · exact block2
  rcases i with _|i
  · exact block3
  rcases i with _|i
  · exact block4
  rcases i with _|i
  · exact block5
  rcases i with _|i
  · exact block6
  rcases i with _|i
  · exact block7
  rcases i with _|i
  · exact block8
  rcases i with _|i
  · exact block9
  rcases i with _|i
  · exact block10
  rcases i with _|i
  · exact block11
  rcases i with _|i
  · exact block12
  rcases i with _|i
  · exact block13
  rcases i with _|i
  · exact block14
  rcases i with _|i
  · exact block15
  rcases i with _|i
  · exact block16
  rcases i with _|i
  · exact block17
  rcases i with _|i
  · exact block18
  rcases i with _|i
  · exact block19
  rcases i with _|i
  · exact block20
  rcases i with _|i
  · exact block21
  rcases i with _|i
  · exact block22
  rcases i with _|i
  · exact block23
  rcases i with _|i
  · exact block24
  rcases i with _|i
  · exact block25
  rcases i with _|i
  · exact block26
  rcases i with _|i
  · exact block27
  rcases i with _|i
  · exact block28
  rcases i with _|i
  · exact block29
  rcases i with _|i
  · exact block30
  rcases i with _|i
  · exact block31
  rcases i with _|i
  · exact block32
  rcases i with _|i
  · exact block33
  rcases i with _|i
  · exact block34
  rcases i with _|i
  · exact block35
  rcases i with _|i
  · exact block36
  rcases i with _|i
  · exact block37
  rcases i with _|i
  · exact block38
  rcases i with _|i
  · exact block39
  rcases i with _|i
  · exact block40
  rcases i with _|i
  · exact block41
  rcases i with _|i
  · exact block42
  rcases i with _|i
  · exact block43
  rcases i with _|i
  · exact block44
  rcases i with _|i
  · exact block45
  rcases i with _|i
  · exact block46
  rcases i with _|i
  · exact block47
  rcases i with _|i
  · exact block48
  rcases i with _|i
  · exact block49
  rcases i with _|i
  · exact block50
  rcases i with _|i
  · exact block51
  rcases i with _|i
  · exact block52
  rcases i with _|i
  · exact block53
  rcases i with _|i
  · exact block54
  rcases i with _|i
  · exact block55
  rcases i with _|i
  · exact block56
  rcases i with _|i
  · exact block57
  rcases i with _|i
  · exact block58
  rcases i with _|i
  · exact block59
  rcases i with _|i
  · exact block60
  rcases i with _|i
  · exact block61
  rcases i with _|i
  · exact block62
  rcases i with _|i
  · exact block63
  rcases i with _|i
  · exact block64
  rcases i with _|i
  · exact block65
  rcases i with _|i
  · exact block66
  rcases i with _|i
  · exact block67
  rcases i with _|i
  · exact block68
  rcases i with _|i
  · exact block69
  rcases i with _|i
  · exact block70
  rcases i with _|i
  · exact block71
  rcases i with _|i
  · exact block72
  rcases i with _|i
  · exact block73
  rcases i with _|i
  · exact block74
  rcases i with _|i
  · exact block75
  rcases i with _|i
  · exact block76
  rcases i with _|i
  · exact block77
  rcases i with _|i
  · exact block78
  rcases i with _|i
  · exact block79
  rcases i with _|i
  · exact block80
  rcases i with _|i
  · exact block81
  rcases i with _|i
  · exact block82
  rcases i with _|i
  · exact block83
  rcases i with _|i
  · exact block84
  rcases i with _|i
  · exact block85
  rcases i with _|i
  · exact block86
  rcases i with _|i
  · exact block87
  rcases i with _|i
  · exact block88
  rcases i with _|i
  · exact block89
  omega

end LU.Squares.Sieve
