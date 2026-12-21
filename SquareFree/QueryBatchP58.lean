module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece3134_0_0 : part store 3134 0 0 144 = true := by decide +kernel
private theorem piece3134_0_144 : part store 3134 0 144 145 = true := by decide +kernel
private theorem piece3134_0_289 : part store 3134 0 289 144 = true := by decide +kernel
private theorem piece3134_0_433 : part store 3134 0 433 145 = true := by decide +kernel
private theorem piece3134_0_578 : part store 3134 0 578 145 = true := by decide +kernel
private theorem piece3134_0_723 : part store 3134 0 723 144 = true := by decide +kernel
private theorem piece3134_0_867 : part store 3134 0 867 145 = true := by decide +kernel
private theorem piece3134_0_1012 : rest store 3134 0 1012 = true := by decide +kernel
private theorem piece3134_1_0 : part store 3134 1 0 144 = true := by decide +kernel
private theorem piece3134_1_144 : part store 3134 1 144 145 = true := by decide +kernel
private theorem piece3134_1_289 : part store 3134 1 289 144 = true := by decide +kernel
private theorem piece3134_1_433 : part store 3134 1 433 145 = true := by decide +kernel
private theorem piece3134_1_578 : part store 3134 1 578 145 = true := by decide +kernel
private theorem piece3134_1_723 : part store 3134 1 723 144 = true := by decide +kernel
private theorem piece3134_1_867 : part store 3134 1 867 145 = true := by decide +kernel
private theorem piece3134_1_1012 : rest store 3134 1 1012 = true := by decide +kernel
private theorem piece3134_2_0 : part store 3134 2 0 144 = true := by decide +kernel
private theorem piece3134_2_144 : part store 3134 2 144 145 = true := by decide +kernel
private theorem piece3134_2_289 : part store 3134 2 289 144 = true := by decide +kernel
private theorem piece3134_2_433 : part store 3134 2 433 145 = true := by decide +kernel
private theorem piece3134_2_578 : part store 3134 2 578 145 = true := by decide +kernel
private theorem piece3134_2_723 : part store 3134 2 723 144 = true := by decide +kernel
private theorem piece3134_2_867 : part store 3134 2 867 145 = true := by decide +kernel
private theorem piece3134_2_1012 : rest store 3134 2 1012 = true := by decide +kernel
private theorem piece3134_3_0 : part store 3134 3 0 144 = true := by decide +kernel
private theorem piece3134_3_144 : part store 3134 3 144 145 = true := by decide +kernel
private theorem piece3134_3_289 : part store 3134 3 289 144 = true := by decide +kernel
private theorem piece3134_3_433 : part store 3134 3 433 145 = true := by decide +kernel
private theorem piece3134_3_578 : part store 3134 3 578 145 = true := by decide +kernel
private theorem piece3134_3_723 : part store 3134 3 723 144 = true := by decide +kernel
private theorem piece3134_3_867 : part store 3134 3 867 145 = true := by decide +kernel
private theorem piece3134_3_1012 : rest store 3134 3 1012 = true := by decide +kernel
private theorem frame3134 : portion store 3134 1 := (portion.one (i:=3134) (n:=4) (tailChecks.join
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=144) piece3134_0_0
(rest.prepend (a:=144) (n:=145) piece3134_0_144
(rest.prepend (a:=289) (n:=144) piece3134_0_289
(rest.prepend (a:=433) (n:=145) piece3134_0_433
(rest.prepend (a:=578) (n:=145) piece3134_0_578
(rest.prepend (a:=723) (n:=144) piece3134_0_723
(rest.prepend (a:=867) (n:=145) piece3134_0_867
piece3134_0_1012))))))))
(tailChecks.one (rest.prepend (a:=0) (n:=144) piece3134_1_0
(rest.prepend (a:=144) (n:=145) piece3134_1_144
(rest.prepend (a:=289) (n:=144) piece3134_1_289
(rest.prepend (a:=433) (n:=145) piece3134_1_433
(rest.prepend (a:=578) (n:=145) piece3134_1_578
(rest.prepend (a:=723) (n:=144) piece3134_1_723
(rest.prepend (a:=867) (n:=145) piece3134_1_867
piece3134_1_1012)))))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=144) piece3134_2_0
(rest.prepend (a:=144) (n:=145) piece3134_2_144
(rest.prepend (a:=289) (n:=144) piece3134_2_289
(rest.prepend (a:=433) (n:=145) piece3134_2_433
(rest.prepend (a:=578) (n:=145) piece3134_2_578
(rest.prepend (a:=723) (n:=144) piece3134_2_723
(rest.prepend (a:=867) (n:=145) piece3134_2_867
piece3134_2_1012))))))))
(tailChecks.one (rest.prepend (a:=0) (n:=144) piece3134_3_0
(rest.prepend (a:=144) (n:=145) piece3134_3_144
(rest.prepend (a:=289) (n:=144) piece3134_3_289
(rest.prepend (a:=433) (n:=145) piece3134_3_433
(rest.prepend (a:=578) (n:=145) piece3134_3_578
(rest.prepend (a:=723) (n:=144) piece3134_3_723
(rest.prepend (a:=867) (n:=145) piece3134_3_867
piece3134_3_1012)))))))))) (by decide +kernel))
private theorem piece3135_0_0 : part store 3135 0 0 155 = true := by decide +kernel
private theorem piece3135_0_155 : part store 3135 0 155 156 = true := by decide +kernel
private theorem piece3135_0_311 : part store 3135 0 311 156 = true := by decide +kernel
private theorem piece3135_0_467 : part store 3135 0 467 156 = true := by decide +kernel
private theorem piece3135_0_623 : part store 3135 0 623 156 = true := by decide +kernel
private theorem piece3135_0_779 : rest store 3135 0 779 = true := by decide +kernel
private theorem piece3135_1_0 : part store 3135 1 0 155 = true := by decide +kernel
private theorem piece3135_1_155 : part store 3135 1 155 156 = true := by decide +kernel
private theorem piece3135_1_311 : part store 3135 1 311 156 = true := by decide +kernel
private theorem piece3135_1_467 : part store 3135 1 467 156 = true := by decide +kernel
private theorem piece3135_1_623 : part store 3135 1 623 156 = true := by decide +kernel
private theorem piece3135_1_779 : rest store 3135 1 779 = true := by decide +kernel
private theorem piece3135_2_0 : part store 3135 2 0 155 = true := by decide +kernel
private theorem piece3135_2_155 : part store 3135 2 155 156 = true := by decide +kernel
private theorem piece3135_2_311 : part store 3135 2 311 156 = true := by decide +kernel
private theorem piece3135_2_467 : part store 3135 2 467 156 = true := by decide +kernel
private theorem piece3135_2_623 : part store 3135 2 623 156 = true := by decide +kernel
private theorem piece3135_2_779 : rest store 3135 2 779 = true := by decide +kernel
private theorem piece3135_3_0 : part store 3135 3 0 155 = true := by decide +kernel
private theorem piece3135_3_155 : part store 3135 3 155 156 = true := by decide +kernel
private theorem piece3135_3_311 : part store 3135 3 311 156 = true := by decide +kernel
private theorem piece3135_3_467 : part store 3135 3 467 156 = true := by decide +kernel
private theorem piece3135_3_623 : part store 3135 3 623 156 = true := by decide +kernel
private theorem piece3135_3_779 : rest store 3135 3 779 = true := by decide +kernel
private theorem frame3135 : portion store 3135 1 := (portion.one (i:=3135) (n:=4) (tailChecks.join
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=155) piece3135_0_0
(rest.prepend (a:=155) (n:=156) piece3135_0_155
(rest.prepend (a:=311) (n:=156) piece3135_0_311
(rest.prepend (a:=467) (n:=156) piece3135_0_467
(rest.prepend (a:=623) (n:=156) piece3135_0_623
piece3135_0_779))))))
(tailChecks.one (rest.prepend (a:=0) (n:=155) piece3135_1_0
(rest.prepend (a:=155) (n:=156) piece3135_1_155
(rest.prepend (a:=311) (n:=156) piece3135_1_311
(rest.prepend (a:=467) (n:=156) piece3135_1_467
(rest.prepend (a:=623) (n:=156) piece3135_1_623
piece3135_1_779)))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=155) piece3135_2_0
(rest.prepend (a:=155) (n:=156) piece3135_2_155
(rest.prepend (a:=311) (n:=156) piece3135_2_311
(rest.prepend (a:=467) (n:=156) piece3135_2_467
(rest.prepend (a:=623) (n:=156) piece3135_2_623
piece3135_2_779))))))
(tailChecks.one (rest.prepend (a:=0) (n:=155) piece3135_3_0
(rest.prepend (a:=155) (n:=156) piece3135_3_155
(rest.prepend (a:=311) (n:=156) piece3135_3_311
(rest.prepend (a:=467) (n:=156) piece3135_3_467
(rest.prepend (a:=623) (n:=156) piece3135_3_623
piece3135_3_779)))))))) (by decide +kernel))
theorem part58 : portion store 3134 2 := (portion.join
frame3134
frame3135)
end SquareFreeLists.QueryBatch
