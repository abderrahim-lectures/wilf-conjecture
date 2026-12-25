import Q7Checker

namespace GeneralProfilesD7

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def q7Block_005 : ProfileBlock :=
  { n := 6, p := [1,0,0,5,0], raw := [(2, 8, 0, 15), (3, 12, 0, 35), (4, 16, 0, 70), (5, 20, 0, 126), (6, 24, 0, 210), (7, 28, 0, 330)], recs := [
    { cell := 0, L := 1, typeW := [7], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 411, lowD := 1 },
    { cell := 1, L := 6, typeW := [41], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 829, lowD := 2 },
    { cell := 2, L := 5, typeW := [34], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 2076, lowD := 5 },
    { cell := 3, L := 4, typeW := [27], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 1665, lowD := 4 },
    { cell := 4, L := 3, typeW := [20], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 418, lowD := 1 },
    { cell := 5, L := 5, typeW := [33], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 2097, lowD := 5 },
    { cell := 6, L := 2, typeW := [13], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 843, lowD := 2 },
    { cell := 7, L := 5, typeW := [32], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 2118, lowD := 5 },
    { cell := 8, L := 3, typeW := [19], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 425, lowD := 1 },
    { cell := 9, L := 4, typeW := [25], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 1707, lowD := 4 },
    { cell := 10, L := 5, typeW := [31], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 2139, lowD := 5 },
    { cell := 11, L := 6, typeW := [37], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 857, lowD := 2 },
    { cell := 12, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 516, lowD := 1 },
    { cell := 13, L := 6, typeW := [41], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 829, lowD := 2 },
    { cell := 14, L := 5, typeW := [34], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 2076, lowD := 5 },
    { cell := 15, L := 4, typeW := [27], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 1665, lowD := 4 },
    { cell := 16, L := 3, typeW := [20], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 418, lowD := 1 },
    { cell := 17, L := 5, typeW := [33], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 2097, lowD := 5 },
    { cell := 18, L := 2, typeW := [13], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 843, lowD := 2 },
    { cell := 19, L := 5, typeW := [32], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 2118, lowD := 5 },
    { cell := 20, L := 3, typeW := [19], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 425, lowD := 1 },
    { cell := 21, L := 4, typeW := [25], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 1707, lowD := 4 },
    { cell := 22, L := 5, typeW := [31], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 2139, lowD := 5 },
    { cell := 23, L := 6, typeW := [37], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 857, lowD := 2 }
  ] }

theorem q7Block_005_ok : checkBlock q7Block_005 = true := rfl

end GeneralProfilesD7
