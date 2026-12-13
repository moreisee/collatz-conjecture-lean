module

-- Core Foundations & Bounded Verification
public import Collatz.Basic
public import Collatz.Core
public import Collatz.CycleBounds
public import Collatz.BoundedCheck

-- Descent, Sieve Certificates & Natural Density
public import Collatz.Terras
public import Collatz.Density
public import Collatz.MinimalCounterexample
public import Collatz.SieveCert
public import Collatz.FastBoundedCheck
public import Collatz.DeepCycleBound

-- 2-Adic Dynamics & Logarithmic Density / Tao's 3-Adic Walk
public import Collatz.TwoAdic
public import Collatz.LogDensity

-- Unconditional Cycle Exclusions & Effective Linear Forms in Logarithms
public import Collatz.FareyCycles
public import Collatz.SturmianCycles
public import Collatz.Steiner
public import Collatz.MCycles
public import Collatz.NearSturmianCycles
public import Collatz.ZeroEstimate
public import Collatz.RealInterpDet
public import Collatz.Log23CF
public import Collatz.LinearFormLog
public import Collatz.MCycleFiniteness
public import Collatz.DeepMCycles

-- Terence Tao (2019 / 2022) Theorem 1.1: Almost All Collatz Orbits Are Almost Bounded
public import Collatz.TaoReduction
public import Collatz.TaoFourier
public import Collatz.TaoSection2
public import Collatz.TaoProp114
public import Collatz.TaoProp117
public import Collatz.TaoProp108
public import Collatz.TaoLemma42
public import Collatz.TaoTheorem11

-- Computability & Formalized Mathematical Barriers
public import Collatz.Barriers
public import Collatz.TagSystem
public import Collatz.CounterexampleMaps
public import Collatz.ConwayBarrier

-- Record Krasikov–Lagarias ReachesOne Lower Bounds & Effective Stopping-Time Equality
public import Collatz.StoppingTimeEquality
public import Collatz.KrasikovLagarias
public import Collatz.KrasikovCert

-- Divergence Trichotomy, Universal Basins & Krasikov–Tao Operator Duality
public import Collatz.TaoDivergence
public import Collatz.TaoCycleBounds
public import Collatz.UniversalBasin
public import Collatz.KrasikovOperator
public import Collatz.KrasikovTaoDuality

-- Rhin (1987) Effective Irrationality Measure (κ = 13.3) & Post-Rhin Cycle Exclusions
public import Collatz.ChebyshevLcm
public import Collatz.CycleAmplitudeComplexity
public import Collatz.RhinIntegral
public import Collatz.RhinLog23
public import Collatz.CycleAmplitudeStrip
public import Collatz.PostRhinMCycles
public import Collatz.PostRhinComplexityEntropy

-- Unconditional Tao Remark 1.16 Natural Density, Weak-L² Pushforward & Superpolynomial Savings
public import Collatz.TaoProp117Theta
public import Collatz.TaoSumCondMixing
public import Collatz.TaoNaturalDensityCore
public import Collatz.TaoNaturalDensity
public import Collatz.TaoWeakL2Pushforward
public import Collatz.TaoQuantNaturalDensity

-- Sufficient Sets, 2-Adic Conjugacy Rigidity & World-Record γ = 43/50 (0.86) Krasikov–Lagarias
public import Collatz.MonksSufficiency
public import Collatz.BernsteinTwoAdic
public import Collatz.KrasikovCert13

-- Smooth Chebyshev LCM, Sharpened Rhin (κ = 11.56), Plateau III Strip (C ≤ 2.164) & PNT Prime-Band Toolkit
public import Collatz.SmoothChebyshevLcm
public import Collatz.SmoothRhinPlateau3
public import Collatz.StoppingTimePowerSaving
public import Collatz.PrimeBandPNT

-- Lagarias–Weiss FLLN, Sharp Cramér–Lundberg Peak-Excursion & 3-Adic Birkhoff Equidistribution
public import Collatz.TaoFLLN
public import Collatz.LagariasWeissLaw
public import Collatz.TaoCramerPeak
public import Collatz.TaoBirkhoffErgodic

-- Beating Rhin (1987) (κ = 7.49 < 7.616) & Unconditional Strip Finiteness Past 9/4 (C = 2.253)
public import Collatz.PNTRhinLog23
public import Collatz.StripFinitenessPast94

-- Individual-Orbit Strong Benford's Law, Shifted Mixing & Multi-Block TV Coupling
public import Collatz.CollatzBenford
public import Collatz.TaoShiftedMixing
public import Collatz.CollatzMultiBlockTV

-- Universal Simultaneous 2-Adic Coalescence & Lower-Density Certificates
public import Collatz.Coalescence

-- Frobenius Prime-Band Φ_n Cancellation, Record κ = 7.39 (< 7.616) & Strip Finiteness at 91/40 (2.275)
public import Collatz.FrobeniusPhiRhin
public import Collatz.RecordRhinAndPostPNTCycles

-- Halbeisen–Hungerbühler Optimal Cycle Bounds, qn+1 Maps, & Full ℤ / 3n+d Collatz Theory
public import Collatz.HalbeisenHungerbuhlerAndQMaps
public import Collatz.IntegerCollatzAnd3nPlusD

-- Full Lagarias–Weiss (1992) Gaussian CLT (Down to n^ε, Zero-ε-Gap Almost-Bounded, & Conditional ε = 0)
public import Collatz.CollatzCLT
public import Collatz.CollatzAlmostBoundedCLT

-- Eliahou Cycle Theory, Polynomial / Real / 2-Adic Analogues, Predecessor Trees & Extremal Orbits
public import Collatz.EliahouCycleTheory
public import Collatz.PolynomialCollatz
public import Collatz.PredecessorTree
public import Collatz.ChamberlandRealDynamics
public import Collatz.TwoAdicErgodicity
public import Collatz.ExtremalOrbitsAndTotalStoppingTime

-- Wall-1 Laplace Barriers, Quantile Cycle Obstructions, 3x + 1 / Wild Semigroups & Beatty Stopping-Time Spectrum
public import Collatz.Wall1LaplaceAndBarriers
public import Collatz.QuantileCycleObstructions
public import Collatz.CollatzSemigroup
public import Collatz.StoppingTimeSpectrum

-- Ensemble Benford's Law, Donsker Tightness, Matthews–Watts Maps, Hercher m ≤ 91, Wall-1 Hypercontractive Barriers & Syracuse L^p Phase Transition
public import Collatz.EnsembleBenfordLaw
public import Collatz.CollatzDonskerTightness
public import Collatz.MatthewsWattsMaps
public import Collatz.Hercher91MCycles
public import Collatz.Wall1HypercontractiveBarriers
public import Collatz.SyracuseMeasureLpPhaseTransition

-- Phase 12a Centennial: Wall-1 Diluted-Preimage Barrier, Rational Cycles & Lagarias (1990), Binary Carry Transducer, Donsker Brownian Reflection & Wirsching–Tao Predecessor Tree
public import Collatz.Wall1DilutedPreimageBarrier
public import Collatz.RationalCyclesAndLagarias1990
public import Collatz.BinaryCarryTransducer
public import Collatz.CollatzDonskerReflection
public import Collatz.WirschingPredecessorTree

-- Phase 12b Grand Pentalogy & Complex/Computability/2-Adic Milestones: Collatz LIL, Monks–Yazinski Autoconjugacy, Complex Collatz Dynamics, Lévy Arcsine Laws, LDP/MDP & Kurtz–Simon Π₂⁰ Barrier
public import Collatz.CollatzLIL
public import Collatz.MonksYazinskiAutoconjugacy
public import Collatz.ComplexCollatzDynamics
public import Collatz.CollatzArcsineLaw
public import Collatz.CollatzLargeAndModerateDeviations
public import Collatz.KurtzSimonPi2Barrier

-- Phase 13: Stopping-Time Moments, Peak Martingale Law, Franco–Pomerance Crandall, Brownian Range & Joint Extrema, Predecessor Coalescence Sieve, p-Adic Matthews–Watts Ergodicity, Quadratic Integer Collatz, Gambler's Ruin & Bridge, & S-Unit/Zsigmondy Cycle Theory
public import Collatz.CollatzStoppingTimeMoments
public import Collatz.CollatzPeakMartingaleLaw
public import Collatz.FrancoPomeranceCrandall
public import Collatz.CollatzRangeAndJointExtrema
public import Collatz.PredecessorCoalescenceSieve
public import Collatz.PadicMatthewsWattsErgodicity
public import Collatz.QuadraticIntegerCollatz
public import Collatz.CollatzGamblersRuinAndBridge
public import Collatz.SUnitAndZsigmondyCycleTheory

-- Phase 14a: Franco–Pomerance Density-1 Strong Crandall, Conjugacy Permutation Algebra, Chung's Other LIL, Wall-1 Sobolev/Besov/Harnack & Barriers 7–8, Mahler 3/2 & General FLP, & Applegate–Lagarias Tree Growth
public import Collatz.FrancoPomeranceDensityOne
public import Collatz.ConjugacyPermutationAlgebra
public import Collatz.CollatzChungOtherLIL
public import Collatz.Wall1SobolevAndSpectralGap
public import Collatz.MahlerThreeHalvesAndFLP
public import Collatz.ApplegateLagariasTreeGrowth

-- Phase 14b: Finite-Field Collatz Trichotomy, 2-Adic Multifractal Dimension, Applegate–Lagarias Stopping-Time Lower Bound, Stone Local CLT, Modular Equidistribution, Garner & Korec Power Saving, Strassen Functional LIL, & Wall-1 Barriers 9–10
public import Collatz.FiniteFieldCollatzTrichotomy
public import Collatz.TwoAdicMultifractalDimension
public import Collatz.ApplegateLagariasStoppingTimeLowerBound
public import Collatz.CollatzLocalCLT
public import Collatz.ModularCollatzEquidistribution
public import Collatz.GarnerAndKorecPowerSaving
public import Collatz.CollatzStrassenFunctionalLIL
public import Collatz.Wall1AmenabilityAndCoboundaryBarriers

-- Phase 15a: Symbolic Entropy & Parry MME, Extreme Values & Erdős–Rényi, Transfer Operator & Ruelle Zeta, p-Adic Conjugacy Nowhere-Differentiability & Mahler Schikhof, Quantitative Berry–Esseen & Edgeworth, Lagarias–Belaga–Mignotte 3x+d Cycles, Conway 1987 FRACTRAN PRIMEGAME, & Wall-1 Barrier 11 + Renewal–Hellinger–Parseval Closure
public import Collatz.CollatzSymbolicEntropyAndParryMME
public import Collatz.CollatzExtremeValuesAndErdosRenyi
public import Collatz.CollatzTransferOperatorAndRuelleZeta
public import Collatz.PadicConjugacyNonDifferentiability
public import Collatz.CollatzBerryEsseenAndEdgeworth
public import Collatz.LagariasBelagaMignotteCycles
public import Collatz.ConwayFractranPrimegame
public import Collatz.Wall1FourierCoboundaryBarrier

-- Phase 15b: Hyperbolic Real Quadratic Pell-Unit Collatz, Walsh–Collatz Koopman Spectrum, Modular Expander & Fourier Walk, ℤ_{(2)} / ℤ[1/3] Collapse & Record Lifts, GL_2(ℚ) Free Monoid vs Metabelian Group, Base-3/2 Non-Regularity & Josephus J_3, Feller Local Time & Kesten LIL, & Unconditional Collatz Renewal & Inspection Paradox
public import Collatz.RealQuadraticCollatz
public import Collatz.CollatzKoopmanAndWalshSpectrum
public import Collatz.CollatzModularExpanderAndFourierWalk
public import Collatz.RationalLocalizationAndSIntegerCollatz
public import Collatz.CollatzAffineFreeMonoidAndGroup
public import Collatz.BaseThreeHalvesAndJosephus
public import Collatz.CollatzLocalTimeAndSignChanges
public import Collatz.CollatzRenewalAndInspectionParadox

-- Phase 16a (Half-Million-LOC Milestone): Hurwitz Quaternion Collatz, Diaconis–Fulman Carry Markov & Popcount, Wall-1 PF Renewal Tower & Anti-Coincidence Floor, Fuss–Catalan Ballot & Wald/Azuma, 2-Adic Livšic Cohomology & Gordin, Zero-PNT Effective {1, log 2, log 3, log 5, log 7} & Complete 3x±1 / 5x±1 / 7x±1 1-Cycles, Joint Benford Base-B Obstruction Trichotomy, 2-Adic Volkenborn Integrals, & Syracuse Wiener–Hopf & Spitzer Ladder
public import Collatz.HurwitzQuaternionCollatz
public import Collatz.CollatzCarryMarkovAndPopcount
public import Collatz.Wall1PerronFrobeniusRenewalTower
public import Collatz.FussCatalanStoppingTimeAndWald
public import Collatz.TwoAdicLivsicCohomologyAndGordin
public import Collatz.EffectiveLog235AndFiveXOneCycles
public import Collatz.EffectiveLog2357AndSevenXOneCycles
public import Collatz.CollatzJointBenfordBaseObstruction
public import Collatz.TwoAdicVolkenbornIntegrals
public import Collatz.SyracuseWienerHopfAndSpitzerLadder

-- Phase 16b (10,000-Axioms Milestone): Negative 3x + 1 / Positive 3x - 1 m-Cycles (1 ≤ m ≤ 20), Minimal 2-Adic Mealy Transducers & L_k^{coeff} DFAs, Zero-PNT Complete 5x ± 1 / 7x ± 1 1..3-Cycles, 2-Adic Mahler C^ω/C^1-Obstruction & Prime-p Van Der Put, Parity Runs & Wald–Wolfowitz 4×4 Digram Law, 2-Adic Collatz–Bernoulli Volkenborn Moments / Cumulants / Kubota–Leopoldt C^ω, & Function-Field 𝔽_2[t]/𝔽_3[t] + Cyclotomic ℤ[ζ_8] Collatz & Lyapunov No-Go
public import Collatz.NegativeCollatzMCycles
public import Collatz.CollatzMealyTransducersAndAutomata
public import Collatz.FiveAndSevenXOneTwoAndThreeCycles
public import Collatz.TwoAdicMahlerAndVanDerPut
public import Collatz.CollatzParityRunsAndTransitionLaw
public import Collatz.CollatzBernoulliVolkenbornMoments
public import Collatz.FunctionFieldAndCyclotomicCollatz

-- Phase 16c (Stages 169–177): Sub-Stepped 6-Factor Smooth Rhin, Wall-1 Barriers 12–13 & Min-Floor, Terras–Cramér Ballot Survival Law, Negative 3x + 1 Record m ≤ 27, Three-Basin Negative Krasikov–Lagarias X^{43/50}, 2-Adic Bit-Flip Involution & ℤ[1/3] Localization, Multi-Block TV Sharp Converse & Mod-3^m DFT, Inverse-Tree Bellman Ladder & Rational Cycles, & Syracuse Prime-Modulus Spectral Gap + a = 4 p-Adic Mutual-Singularity Phase Transition
public import Collatz.SubsteppedSixFactorRhinLog23
public import Collatz.Wall1Barrier12And13AndMinFloor
public import Collatz.TerrasCramerBallotSurvivalLaw
public import Collatz.NegativeCollatzMCyclesRecord27
public import Collatz.ThreeBasinNegativeKrasikovLagarias
public import Collatz.TwoAdicBitFlipInvolutionAndLocalization
public import Collatz.CollatzMultiBlockTVSharpConverseAndDFT
public import Collatz.CollatzInverseTreeAndRationalCycles
public import Collatz.SyracusePrimeModulusSpectralGapAndSingularity

-- Phase 16d (Stages 179–190 — 600,000+-Library-LOC & 12,960-Axioms Milestone): Zero-PNT Higher m-Cycles (3x ± 1 m ≤ 7, 5x ± 1 m ≤ 6, 7x ± 1 m ≤ 7, 9x ± 1 m ≤ 5, & Parameterized Odd-a 11..29), Class-Number-1 & Split-Complex / M_2(ℤ) / 𝔽_q[t] Collatz Atlas, Consecutive Coalescence & 3·Φ(n) Integrality, 2-Adic Hausdorff / Lagarias–Weiss BRW / Ruelle Spectral Gap, 2-Adic Volkenborn / Non-C^1 / Parity Bias & 5x+1/7x+1 Survival, Circular m-Cycles & Odd-Prime Kubota–Leopoldt C^ω, & Wall-1 Barriers 15–19 + Mod-(3^d · m) CRT Decoupling
public import Collatz.FiveAndSevenXOneFourAndFiveCycles
public import Collatz.EuclideanImaginaryQuadraticCollatz
public import Collatz.ConsecutiveCoalescenceAndPhiIntegrality
public import Collatz.TwoAdicHausdorffDimensionLagariasWeissAndCycleMeans
public import Collatz.SixCyclesAndSevenXFiveCyclesZeroPNT
public import Collatz.FifthEuclideanSplitComplexAndPrimeFieldCollatz
public import Collatz.TwoAdicStoppingTimeVolkenbornAndParityBias
public import Collatz.RealQuadraticAndMatrixCollatz
public import Collatz.NineAndSevenXMinusHigherCyclesZeroPNT
public import Collatz.CircularMCycleSpectrumAndOddPrimeKubotaLeopoldt
public import Collatz.Wall1Barriers15To19AndCRTDecoupling
public import Collatz.ParameterizedOddACycleEliminationZeroPNT

-- Phase 17–18 (Stages 192–208 — 200-Module Milestone, 688,729-Library-LOC & 15,289-Axioms Checkpoint): Zero-PNT Higher m-Cycles (3x + 1 m ≤ 13 & C.K ≤ 1,635, 3x - 1 ≤ 664, 5x ± 1 m ≤ 8, 7x - 1 m = 8, 9x ± 1 m = 6..7, 15x ± 1 m = 5, 181x + 1 Ramanujan–Nagell, & Odd-a 31..301), Elementary Unbounded k = 2 (a ≤ 501) / k = 3 (a ≤ 101) / 3x ± 1 (k = 3..7), Scaled Krasikov/Korec & 3-Basin 5x + 1 Drops, Pair Coalescence & c_20 World Records + Fat Cantor Div_a, Half-Int & π = 2 Hurwitz 128-/48-Map Atlases, Wall-1 Barrier 20–21 / Poisson [3/5, 5/3] & [5/7, 9/7] / Affine L^2→L^p / L^2→L^{3/2} & KL > 0, Class-Number-2 & Real Quadratic Exponential Gliders / Multifractal τ(q), Backward Syracuse Nilpotency & Coset-Lock, & Mod-1024 Sieves / Sharpened Route-C 7000
public import Collatz.RecordEightCyclesFiveSevenAndFifteenZeroPNT
public import Collatz.HigherOddACyclesAndNineCyclesZeroPNT
public import Collatz.ScaledKrasikovAndKorecDropExponents
public import Collatz.PairCoalescenceGatesAndFourierTransferLaw
public import Collatz.TenCyclesRouteCThirtyFiveToFiftyNineZeroPNT
public import Collatz.HurwitzQuaternionChiralSixCyclesAndFatCantorDiv
public import Collatz.Wall1AffineL2ToLpBridgeAndPoissonIsometry
public import Collatz.ClassNumberTwoGlidersAndBackwardSyracuseNilpotency
public import Collatz.ElevenTwelveCyclesAndSixtyOneToHundredOneZeroPNT
public import Collatz.MellinWaveletRayObstructionAndRenyiSpectrum
public import Collatz.MultiCosetNilpotencyZ11GlidersAndElementaryHighMCycles
public import Collatz.ThreeHundredFiveOddStepThirteenValleyCyclesZeroPNT
public import Collatz.RealQuadraticGlidersMultifractalTauAndBackwardSyracuseKL
public import Collatz.QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC
public import Collatz.SupercriticalElementaryCyclesMod1024SieveAndRealGliders
public import Collatz.ThousandOddStepCyclesMod1024AndHundredFiftyThreeToThreeHundredOneZeroPNT
public import Collatz.HurwitzHalfIntFixedPointsAndElementaryUnboundedCycles

-- Phase 19 (Stages 210–227 — 830,575-Library-LOC & 19,139-Axioms Checkpoint): Zero-PNT Higher Odd-Step Barriers (`mod 16384` `C.K ≤ 4,000` / `5,000` / `6,290` & `mod 32768` `OPT K = 15` `C.K ≤ 8,285`), Complete `[303..1,251]` Odd-`a` Route-C Censuses, Unbounded Elementary `k = 3..12` & `[10,003..30,001]` / Direct-Return `≤ 200` Closures, Mersenne & Gap-Binomial Pair Coalescence (`c_24` / `AP(443)`), Haar–Lyapunov / Barina CF Barriers & Ternary Sidebands, Two-Point Valuation Coupling & Dual Syracuse `3^m`-Nilpotency, Nilpotent `B_{back}` Mixing & `𝔽_p` Coset Rotational DFT Symmetries, Class-Number-1 Heegner Repellers / Stark–Heegner Lattice / Real Quadratic Pell Indefiniteness, & Complete `24`-Element Binary Tetrahedral `2T` + `D_4` Quaternionic Critical Radius
public import Collatz.FourThousandOddStepCyclesMod16384AndThreeHundredThreeToFiveHundredFiftyOneZeroPNT
public import Collatz.MersenneGateCoalescencePhaseTransitionAndAPDensity
public import Collatz.UnboundedThreeOddStepThousandAndDirectHundredZeroPNT
public import Collatz.GapBinomialCoalescenceOrderBoundAndSporadicGates
public import Collatz.FiveThousandOddStepCyclesAndFiveHundredFiftyThreeToSevenFiftyOneZeroPNT
public import Collatz.UnboundedFourToEightCyclesAndTwoHundredToThreeFiftyZeroPNT
public import Collatz.HaarLyapunovBarinaCFBarriersAndSidebands
public import Collatz.TwoPointValuationCouplingDriftAndDualSyracuseDuality
public import Collatz.SixThousandTwoHundredNinetyOddStepAndThousandOneZeroPNT
public import Collatz.UnboundedUpToTenThousandAndDirectSixtyCyclesZeroPNT
public import Collatz.HeegnerClassOneObstructionAndCriticalRepeller
public import Collatz.NilpotentModularMixingAndAdicBiasDuality
public import Collatz.StarkHeegnerCompleteLatticeAndPrimeSplittingDuality
public import Collatz.RealQuadraticPellUnitNormIndefinitenessAndConductorDuality
public import Collatz.HurwitzBinaryTetrahedralGroupAndD4CollatzCritRadius
public import Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
public import Collatz.EightThousandTwoHundredEightyFiveOddStepMod32768AndOneTwoFiveOneZeroPNT
public import Collatz.UnboundedNineToTwelveAndTwoHundredOddStepDirectZeroPNT

-- Phase 20 (Stages 229–251 — 1,048,300-Library-LOC & 24,500-Axioms Milestone): ZERO-PNT `OPT K = 16/17/18` (`mod 65536`/`131072`/`262144`) `3x + 1` Cycle Barriers (`C.K ≤ 10,000 / 11,610 / 12,500 / 13,500 / 14,000`) & Complete `[1,253..2,501]` Route-C Censuses (`[3..2,501]`, `7,500` Sign-Cases), Unbounded Elementary `C.K = 13..25` & `[3..125,001]` (`C.K = 3, 4`) + Deep Direct-Return (`5x±1 ≤ 400`, `7x±1 ≤ 500`, `[13..59]x±1`), Coset Isometry & `(a, s)`-Invariance of `C_p^2`, Divisibility Eigenvalue Inheritance (`Spec(P_m) ⊆ Spec(P_n)`), Anti-Phase `a ≡ -2^v` Resonance & Pair-Sum `±2^v` Wraparound Trace + Constructive `100`-Step `99.976%` Terras Density, `2^K`-Block Renewal & `0.9660^{Km}` Block Absorption + `χ²/TV/KL` Contraction, Krasikov–Lagarias Backward Perron Jordan Nilpotency (`(B_M - E)^M = 0`, `λ_PF(s) > 1`) & Finite-Horizon Entropy CLT (`2.409`), Two-Point `D_t = 0` Coalescence Tube & All-`(K, M)` Joint Adic Jordan Collapse, Infinite `d = 1..5` Binary Diamonds & Global `S_K` Survivor Injectivity (`K ≤ 31`) + `4ℤ` Crossing Ladder (`K ≤ 120`, Witnesses `{4, 8, 12, 16}`), Cyclotomic `ℤ[ζ_8]`/`ℤ[ζ_{12}]`/`ℤ[ζ_5]`/`ℤ[ζ_7]` & Pure Cubic Non-Abelian `S_3` (`ℤ[∛2]`, `ℤ[∛3]`) Unit/Ramification Classifications, & `E_8` Integral Octonion (`𝕆_ℤ`, `240` Kissing Units, Moufang Non-Associativity & Associator Bifurcation) Collatz Theory
public import Collatz.CosetIsometryAndMultiplierShiftSpectralInvariance
public import Collatz.TerrasStoppingPlateausAndModularEigenvalueInheritance
public import Collatz.CyclotomicQuarticCollatzAndTwelveRootUnitLattice
public import Collatz.FourierAntiPhaseResonanceAndBallotTailBounds
public import Collatz.DyadicWraparoundTraceLawsAndHundredStepDensity
public import Collatz.TenThousandOddStepMod65536AndOneFiveZeroOneZeroPNT
public import Collatz.BlockRenewalIndependenceAndAdicDecouplingTheorem
public import Collatz.CyclotomicQuinticCyclicGaloisAndGoldenRamification
public import Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction
public import Collatz.UnboundedThirteenToFifteenAndFourHundredDirectZeroPNT
public import Collatz.ElevenThousandSixHundredTenOddStepMod131072AndOneSevenFiveOneZeroPNT
public import Collatz.KrasikovLagariasBackwardPerronAndFiniteHorizonEntropyLaw
public import Collatz.CyclotomicSexticSplitTwoAndCubicSubfieldCollatz
public import Collatz.TwelveThousandFiveHundredOddStepMod262144AndTwoThousandOneZeroPNT
public import Collatz.PureCubicNonAbelianGaloisRamificationAndUnitCollatz
public import Collatz.ThirteenThousandFiveHundredOddStepMod262144AndTwoTwoFiveOneZeroPNT
public import Collatz.TwoPointCoalescenceTubeAndJointAdicJordanCollapse
public import Collatz.UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT
public import Collatz.InfiniteBinaryDiamondsAndSurvivorInjectivity
public import Collatz.FourteenThousandOddStepMod262144AndTwoFiveZeroOneZeroPNT
public import Collatz.AnalyticSurvivorInjectivityAndFourZCrossingLadder
public import Collatz.OctonionE8IntegralLatticeAndNonAssociativeCollatz
public import Collatz.UnboundedEightToTenAndThirtyOneToFiftyNineDirectZeroPNT

-- Phase 21 (Stages 253–276): Double-Century to Vigesimal Ladders, Mod-1048576 Valleys & Zero-PNT
public import Collatz.DoubleCenturySurvivorLadderAndKrasikovMultiBaseDuality
public import Collatz.CyclotomicNinthAndBiquadraticSubfieldCollatz
public import Collatz.UnboundedElevenToFifteenAndSixtyOneToNinetyNineDirectZeroPNT
public import Collatz.FourteenThousandNineHundredThirtyFiveOddStepMod262144AndTwoSevenFiveOneZeroPNT
public import Collatz.UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder
public import Collatz.NonPrincipalClassNumberThreeAndFourCollatz
public import Collatz.UnboundedSixteenToTwentyAndCenturyOneToOneFortyNineDirectZeroPNT
public import Collatz.FifteenThousandSixHundredOddStepMod524288AndThreeThousandOneZeroPNT
public import Collatz.UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder
public import Collatz.CyclotomicFifteenthAndSixteenthOcticCollatz
public import Collatz.FunctionFieldPolynomialCollatzAndCarryObstruction
public import Collatz.UnboundedTwentyOneToTwentyFiveAndOneFiftyOneToOneNinetyNineDirectZeroPNT
public import Collatz.ValleyOneThreeOneMillionMod1048576AndThreeTwoFiveOneZeroPNT
public import Collatz.FractranConwayUniversalityAndExtensionFieldCollatz
public import Collatz.CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder
public import Collatz.TwoAdicConjugacyTopShiftAndParityVectorIsomorphism
public import Collatz.UnboundedTwentySixToThirtyAndTwoZeroOneToTwoFourNineDirectZeroPNT
public import Collatz.WirschingBackwardPredecessorTreeAndThreeAdicLeafLaw
public import Collatz.ValleyOneEightTwoMillionMod1048576AndThreeFiveZeroOneZeroPNT
public import Collatz.UnboundedThirtyOneToThirtyFiveAndTwoFiftyOneToTwoNinetyNineDirectZeroPNT
public import Collatz.UniversalQBaseHaagerupLarsenSingleRingAndVigesimalLadder
public import Collatz.ValleyTwoThreeThreeMillionMod1048576AndThreeSevenFiveOneZeroPNT
public import Collatz.CycleResonanceTraceLawRuelleZetaSymmetryAndCenturyWitnessLadder
public import Collatz.FortySevenThousandFourHundredSixtySevenOddStepMod1048576AndFourThousandOneZeroPNT
public import Collatz.UnboundedThirtySixToFortyAndThreeZeroOneToThreeFortyNineDirectZeroPNT
public import Collatz.KrasikovLagariasDifferenceInequalitiesAndPiOneLowerBound
public import Collatz.KrasikovLagariasEightyFourHundredthsRecordPiOneBound
public import Collatz.ValleyThreeFourZeroMillionMod2097152AndFourTwoFiveOneZeroPNT
public import Collatz.UnboundedFortyOneToFortyFiveAndThreeFiftyOneToThreeNinetyNineDirectZeroPNT
public import Collatz.KrasikovLagariasEightyFiveHundredthsBeyondRecordPiOneBound
public import Collatz.ExactSFoldRuelleZetaPolynomialAndQBaseFrobeniusIdentities
public import Collatz.UnboundedFortySixToFiftyAndFourZeroOneToFourFortyNineDirectZeroPNT
public import Collatz.KrasikovLagariasK13TreeAndFirstThirdCert
public import Collatz.KrasikovLagariasK13SecondThirdCert
public import Collatz.ValleyThreeNineFourMillionMod2097152AndFourFiveZeroOneZeroPNT
public import Collatz.KrasikovLagariasEightySixHundredthsPiOneBound
public import Collatz.UnboundedFiftyOneToFiftyFiveAndFourFiftyOneToFourNinetyNineDirectZeroPNT
public import Collatz.UnboundedFiftySixToSixtyAndFiveZeroOneToFiveFortyNineDirectZeroPNT
public import Collatz.ValleyFourFourEightMillionMod2097152AndFourSevenFiveOneZeroPNT
public import Collatz.KirchhoffIntegralityGaltonWatsonPhaseTransitionAndDoubleMillenniumLadder
public import Collatz.FiveXSevenXFractalBasinAndThreeXMinusOneMultiBasinBounds
public import Collatz.UniversalBasinEightySixHundredthsAndFractalZeroOneDichotomies
public import Collatz.TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder
public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.ValleyFiveZeroThreeMillionMod2097152AndFiveThousandOneZeroPNT
public import Collatz.TwoPowerFourierTransferTerrasCramerDualityAndKMinFivePrimeTier
public import Collatz.KrasikovLagariasEightySevenFiveTreeZero
public import Collatz.UnboundedSixtySixToSeventyAndParametricFamiliesZeroPNT
public import Collatz.KrasikovLagariasEightySevenFiveTreeTwo
public import Collatz.BirkhoffRotationCycleBoundAndTwoPowTwentyNineZeroPNT
public import Collatz.ThreeAdicL2CriticalityShellToLqReductionAndFortyFourPointLadder
public import Collatz.ValleyTwoPowThirtyPartOneZeroPNT
public import Collatz.ValleyTwoPowThirtyPartTwoZeroPNT
public import Collatz.UnboundedSixtyOneToSixtyFiveAndFiveFiftyOneToFiveNinetyNineDirectZeroPNT
public import Collatz.KrasikovLagariasEightySevenFiveCheckZeroA
public import Collatz.KrasikovLagariasEightySevenFiveCheckZeroB
public import Collatz.KrasikovLagariasEightySevenFiveCheckZeroC
public import Collatz.KrasikovLagariasEightySevenFiveCheckZeroD
public import Collatz.KrasikovLagariasEightySevenFiveCheckZeroE
public import Collatz.KrasikovLagariasEightySevenFiveCheckZeroF
public import Collatz.KrasikovLagariasEightySevenFiveCheckZeroG
public import Collatz.KrasikovLagariasEightySevenFiveCheckTwoA
public import Collatz.KrasikovLagariasEightySevenFiveCheckTwoB
public import Collatz.KrasikovLagariasEightySevenFiveCheckTwoC
public import Collatz.KrasikovLagariasEightySevenFiveCheckTwoD
public import Collatz.ValleyTwoPowThirtyPartThreeZeroPNT
public import Collatz.ValleyTwoPowThirtyPartFourZeroPNT
public import Collatz.KrasikovLagariasEightySevenFiveCheckTwoE
public import Collatz.KrasikovLagariasEightySevenFiveCheckTwoF
public import Collatz.KrasikovLagariasEightySevenFiveCheckTwoG
public import Collatz.KrasikovLagariasEightySevenFiveCheckTwoH
public import Collatz.KrasikovLagariasEightySevenFivePiOneBound
public import Collatz.ValleyTwoPowThirtyPartFiveZeroPNT
public import Collatz.ValleyTwoPowThirtyPartSixZeroPNT
public import Collatz.ValleyTwoPowThirtyPartSevenZeroPNT
public import Collatz.ValleyTwoPowThirtyPartEightZeroPNT
public import Collatz.ValleyTwoPowThirtyPartNineZeroPNT
public import Collatz.ValleyTwoPowThirtyPartTenZeroPNT
public import Collatz.ValleyTwoPowThirtyPartElevenZeroPNT
public import Collatz.SeventyNineThousandThreeHundredThirtyFourOddStepAndOneBillionValleyZeroPNT
public import Collatz.KrasikovTwoAdicCollapseAndEightySevenFiveUniversalBasins
public import Collatz.ThreeAdicRadialGreenFunctionUnSingularLocusAndShellOneCascade
public import Collatz.InfiniteParametricMThreeOctaveBandsOrderObstructionsAndCenturyFiveToThirtyOneZeroPNT
public import Collatz.ZeroDataKMinFiveAndSixPrimeEngine
public import Collatz.KMinFivePrimeTierShardOne
public import Collatz.KMinFivePrimeTierShardTwo
public import Collatz.KMinFivePrimeTierShardThree
public import Collatz.KMinFivePrimeTierShardFour
public import Collatz.KMinFiveAndSixPrimeTierShardFive
public import Collatz.KMinSixOpeningFermatPrime257
public import Collatz.CompleteKMinFiveAndOpeningKMinSixPrimeTierAllPrimesLe257
public import Collatz.BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT
public import Collatz.UnboundedSeventyOneToSeventyFiveAndDeeperParametricFamiliesZeroPNT
public import Collatz.ValleyTwoPowThirtyOnePartOneZeroPNT
public import Collatz.ValleyTwoPowThirtyOnePartTwoZeroPNT
public import Collatz.ValleyTwoPowThirtyOnePartThreeZeroPNT
public import Collatz.ValleyTwoPowThirtyOnePartFourZeroPNT
public import Collatz.ValleyTwoPowThirtyOnePartFiveZeroPNT
public import Collatz.ValleyTwoPowThirtyOnePartSixZeroPNT
public import Collatz.WallOnePlancherelShellFourierBridgeAndThreeAdicMomentWitnesses
public import Collatz.ZeroDataSwarBitPackedPrimeEngine
public import Collatz.KMinSixPrimeTierShardOne
public import Collatz.KMinSixPrimeTierShardTwo
public import Collatz.AllPrimesLt300ChiSqTvKlContraction
public import Collatz.UniversalCoprimeMultistepNonlinearKrasikovBarrier
public import Collatz.KrasikovLagariasEightyEightHundredthsParams
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeZero0
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeZero1
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeZero2
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeTwo0
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeTwo1
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeTwo2
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeZero
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeTwo
public import Collatz.KrasikovLagariasEightyEightHundredthsCheckZeroA
public import Collatz.KrasikovLagariasEightyEightHundredthsCheckZeroB
public import Collatz.KrasikovLagariasEightyEightHundredthsCheckZeroC
public import Collatz.KrasikovLagariasEightyEightHundredthsCheckZeroD
public import Collatz.KrasikovLagariasEightyEightHundredthsCheckZeroE
public import Collatz.KrasikovLagariasEightyEightHundredthsCheckZeroF
public import Collatz.KrasikovLagariasEightyEightHundredthsCheckZeroG
public import Collatz.KrasikovLagariasEightyEightHundredthsCheckZeroH
public import Collatz.KrasikovLagariasEightyEightHundredthsCheckZeroI
public import Collatz.KrasikovLagariasEightyEightHundredthsCheckZeroJ
public import Collatz.KrasikovLagariasEightyEightHundredthsCheckZeroK
public import Collatz.KrasikovLagariasEightyEightHundredthsCheckZeroL
public import Collatz.KrasikovLagariasEightyEightHundredthsCheckZeroM
public import Collatz.KrasikovLagariasEightyEightHundredthsCheckZeroN
public import Collatz.KrasikovLagariasEightyEightHundredthsCheckTwoA
public import Collatz.KrasikovLagariasEightyEightHundredthsCheckTwoB
public import Collatz.KrasikovLagariasEightyEightHundredthsCheckTwoC
public import Collatz.KrasikovLagariasEightyEightHundredthsCheckTwoD
public import Collatz.KrasikovLagariasEightyEightHundredthsCheckTwoE
public import Collatz.KrasikovLagariasEightyEightHundredthsCheckTwoF
public import Collatz.KrasikovLagariasEightyEightHundredthsCheckTwoG
public import Collatz.KrasikovLagariasEightyEightHundredthsCheckTwoH
public import Collatz.KrasikovLagariasEightyEightHundredthsCheckTwoI
public import Collatz.KrasikovLagariasEightyEightHundredthsCheckTwoJ
public import Collatz.KrasikovLagariasEightyEightHundredthsCheckTwoK
public import Collatz.KrasikovLagariasEightyEightHundredthsCheckTwoL
public import Collatz.KrasikovLagariasEightyEightHundredthsCheckTwoM
public import Collatz.KrasikovLagariasEightyEightHundredthsPiOneBound
public import Collatz.UniversalBasinEightyEightHundredthsAndFractalZeroOneDichotomies
public import Collatz.DirectReturnSixHundredOneToSixHundredFortyNineEngineZeroPNT
public import Collatz.DirectReturnSixHundredTwentySevenToSixHundredFortyNinePartTwoZeroPNT
public import Collatz.SixHundredThirtyNinePlusShardOneZeroPNT
public import Collatz.SixHundredThirtyNinePlusShardTwoZeroPNT
public import Collatz.SixHundredThirtyNinePlusShardThreeZeroPNT
public import Collatz.SixHundredThirtyNinePlusShardFourZeroPNT
public import Collatz.DirectReturnSixHundredOneToSixHundredFortyNineZeroPNT
public import Collatz.ValleyTwoPowThirtyOnePartSevenZeroPNT
public import Collatz.ValleyTwoPowThirtyOnePartEightZeroPNT
public import Collatz.ValleyTwoPowThirtyOnePartNineZeroPNT
public import Collatz.ValleyTwoPowThirtyOnePartTenZeroPNT
public import Collatz.ValleyTwoPowThirtyOnePartElevenZeroPNT
public import Collatz.ValleyTwoPowThirtyOnePartTwelveZeroPNT
public import Collatz.OneHundredNinetyThousandFiveHundredThirtyFourOddStepAndTwoBillionValleyZeroPNT
public import Collatz.UniversalDensityOneAllLengthCyclesAndMFiveNineFortyFiveZeroPNT
public import Collatz.SevenXAdaptiveMinTreeEngine
public import Collatz.SevenXTwentyNineHundredthsParams
public import Collatz.SevenXTwentyNineHundredthsTreeZero
public import Collatz.SevenXTwentyNineHundredthsTreeFour
public import Collatz.SevenXTwentyNineHundredthsTreeFive
public import Collatz.SevenXTwentyNineHundredthsCheckZeroA
public import Collatz.SevenXTwentyNineHundredthsCheckZeroB
public import Collatz.SevenXTwentyNineHundredthsCheckZeroC
public import Collatz.SevenXTwentyNineHundredthsCheckZeroD
public import Collatz.SevenXTwentyNineHundredthsCheckFourA
public import Collatz.SevenXTwentyNineHundredthsCheckFourB
public import Collatz.SevenXTwentyNineHundredthsCheckFourC
public import Collatz.SevenXTwentyNineHundredthsCheckFourD
public import Collatz.SevenXTwentyNineHundredthsCheckFiveA
public import Collatz.SevenXTwentyNineHundredthsCheckFiveB
public import Collatz.SevenXTwentyNineHundredthsCheckFiveC
public import Collatz.SevenXTwentyNineHundredthsCheckFiveD
public import Collatz.SevenXTwentyNineHundredthsPiOneBound
public import Collatz.GrowingSqrtADensityOneAllCyclesZeroPNT
public import Collatz.WallOneDirichletShellOperatorSharpEnvelopeAndFortyEightPointLadder
public import Collatz.KMinSixPrimeTierShardThree
public import Collatz.KMinSixPrimeTierShardFour
public import Collatz.KMinSixPrimeTierShardFive
public import Collatz.KMinSixPrimeTierShardSix
public import Collatz.AllPrimesLt400ChiSqTvKlContraction
public import Collatz.DirectReturnSixHundredFiftyOneToSixHundredSeventyFiveZeroPNT
public import Collatz.DirectReturnSixHundredFiftyOneToSixHundredNinetyNineZeroPNT
public import Collatz.ValleyThreeBillionPartOneZeroPNT
public import Collatz.ValleyThreeBillionPartTwoZeroPNT
public import Collatz.ValleyThreeBillionPartThreeZeroPNT
public import Collatz.ValleyThreeBillionPartFourZeroPNT
public import Collatz.ValleyThreeBillionPartFiveZeroPNT
public import Collatz.ValleyThreeBillionPartSixZeroPNT
public import Collatz.WallOneParityCollisionDoubleExpTraceNegOneSpikeAndFiftyPointLadder
public import Collatz.WallOneGeneralizedAPCriticalityOperatorNormIllusionAndFiftyOnePointLadder
public import Collatz.BeyondSqrtAFiveNinthsDensityOneZeroPNT
public import Collatz.WallOneUnitaryShiftGramBarrierRationalInjectivityAndFiftyTwoPointLadder
public import Collatz.UnboundedSeventySixToEightyOneTwentyThousandSignCasesZeroPNT
public import Collatz.FiveXAdaptiveMinTreeEngine
public import Collatz.FiveXFortyEightHundredthsParams
public import Collatz.FiveXFortyEightHundredthsTreeZero
public import Collatz.FiveXFortyEightHundredthsTreeOne
public import Collatz.FiveXFortyEightHundredthsTreeThree
public import Collatz.FiveXFortyEightHundredthsTreeFour
public import Collatz.FiveXFortyEightHundredthsCheckZero0
public import Collatz.FiveXFortyEightHundredthsCheckZero1
public import Collatz.FiveXFortyEightHundredthsCheckZero2
public import Collatz.FiveXFortyEightHundredthsCheckZero3
public import Collatz.FiveXFortyEightHundredthsCheckZero4
public import Collatz.FiveXFortyEightHundredthsCheckOne0
public import Collatz.FiveXFortyEightHundredthsCheckOne1
public import Collatz.FiveXFortyEightHundredthsCheckOne2
public import Collatz.FiveXFortyEightHundredthsCheckOne3
public import Collatz.FiveXFortyEightHundredthsCheckOne4
public import Collatz.FiveXFortyEightHundredthsCheckThree0
public import Collatz.FiveXFortyEightHundredthsCheckThree1
public import Collatz.FiveXFortyEightHundredthsCheckThree2
public import Collatz.FiveXFortyEightHundredthsCheckThree3
public import Collatz.FiveXFortyEightHundredthsCheckThree4
public import Collatz.FiveXFortyEightHundredthsCheckFour0
public import Collatz.FiveXFortyEightHundredthsCheckFour1
public import Collatz.FiveXFortyEightHundredthsCheckFour2
public import Collatz.FiveXFortyEightHundredthsCheckFour3
public import Collatz.FiveXFortyEightHundredthsCheckFour4
public import Collatz.FiveXFortyEightHundredthsPiOneBound
public import Collatz.ValleyThreeBillionPartSevenZeroPNT
public import Collatz.ValleyThreeBillionPartEightZeroPNT
public import Collatz.ValleyThreeBillionPartNineZeroPNT
public import Collatz.ValleyThreeBillionPartTenZeroPNT
public import Collatz.ValleyThreeBillionPartElevenZeroPNT
public import Collatz.ValleyThreeBillionPartTwelveZeroPNT
public import Collatz.ThreeBillionValleyZeroPNT
public import Collatz.CoupledTerrasKrasikovBarrierAndDroppingTimeEquivalence
public import Collatz.TwoAdicBiRationalitySignDichotomyAndGlobalLyapunovBarriers
public import Collatz.WallOneTwoAdicCollisionClassificationTwoStepTraceBarrierAndSubcriticalPhase
public import Collatz.ThreeXPlusOneAllKObstructionsAndPopcountCompactnessZeroPNT
public import Collatz.TwoAdicExactLyapunovPadeBlindnessAndGeneralABitFlipTrichotomy
public import Collatz.SignedDigitGapDecouplingAndCarryBase3AllKObstructionsZeroPNT
public import Collatz.AdelicSingularLyapunovBarriersAndBitFlipSharpness
public import Collatz.WallOneAllDOperatorNormIllusionSubcriticalShiftedBlowupAndExactLqSharpness
public import Collatz.LtePowerOfTwoMod24MCircuitAndHalfBalancedAllKZeroPNT
public import Collatz.UnimodalTwoValuedMod48LiftingAndCarryVariationAllKZeroPNT
public import Collatz.ExponentialCouplingDenominatorMod8AutomatonAndTwoCircuitLteZeroPNT
public import Collatz.PhiLatticeThreeBasinCouplingAndSAdelicLyapunovBarriers
public import Collatz.WallOneTelescopingKernelMinkowskiBarrierAndQuarterConeContraction
public import Collatz.ThreePowConstPrefixMCircuitsAndGeneralTwoCircuitCollapseAllKZeroPNT
public import Collatz.BitFlipLevelSetTowerThreeAdicPoleBarrierAndGeneralAEmptyTower
public import Collatz.WallOneIntegerCommutatorChasmRealSpaceFiberSingularBarrierAndJointLaw
public import Collatz.BitRunsThreeNafFiveAndIsoOnesCarrySandwichAllKZeroPNT
public import Collatz.AllMCircuitCascadeTwoAdicTowerThabitAndPowerExclusionAllKZeroPNT
public import Collatz.FourPowDeficitDualOneCountEightAndZeroSieveFifteenAllKZeroPNT
public import Collatz.DyadicRecoveryZ2CycleChasmNowhereDiffAndSharpSAdelicBarrier
public import Collatz.SmallAmplitudeRigidityEqualAscentAndEqualDropTwoCircuitsAllKZeroPNT
public import Collatz.WallOneSharpNineSeventhsBoundAndAllDPositiveConeLasotaYorkeBarrier
public import Collatz.ZeroNecklaceDeficitSevenAndSturmianTwoAdicAmplitudeBootstrapAllKZeroPNT
public import Collatz.ThreeAdicDensityPhiOscillationAllOddMahlerVanDerPutAndLevelSetExpGrowth
public import Collatz.SharpThirteenNineteenFloorEqualDropEvenGapAndGeneralKCascadeAllKZeroPNT
public import Collatz.MultiBranchTwoAdicAmplitudeBootstrapThroughSixAndBernoulliKLadderAllKZeroPNT
public import Collatz.WallOneTFourParsevalEquivalenceUniversalMersenneShiftBlowupAndJacobian
public import Collatz.AllOddPhiMahlerSpectrumFourDirJumpLogSAdelicBarriersAndNegTowerGrowth
public import Collatz.AllMNearUniformMCircuitConservationAndFourParameterAnnihilationZeroPNT
public import Collatz.CyclotomicBalancedBlockCyclesPrefixRigidityAndModThreeFourAllDAllMZeroPNT
public import Collatz.TwoBlockBalancedMCircuitConservationAndCompleteAnnihilationZeroPNT
public import Collatz.ModNineLevelSetTreeTwoPointTwoFiveXRuelleZetaCriticalityAndMersenneVsFiveAdicDensity
public import Collatz.WallOnePureShellTFourParsevalSplitHalfSubmultiplicativityAndOffDiagChasm
public import Collatz.ModFortyEightForcedResiduesPeakValleyLocksAndExactNoOneOneBalancedAllDZeroPNT
public import Collatz.SharpSeventyTwoKFloorEvenGapsSixteenAndFiveParamDivisibilityBlockZeroPNT
public import Collatz.UniversalMersenneGraphBijectionSphereFractionAndJointTwoThreeFiveAdicDensity
public import Collatz.WallOneThreeFiberSliceContractionTwoStepConjugationBlockHadamardAndTwoStepIsometry
public import Collatz.ThreeAdicSymmetricTowerShiftedMonomialBalanceAndTwoSidedWindowRigidityAllKZeroPNT
public import Collatz.MWavePeakValleyProductCRTTowerOneWaveKillAndRBonacciDiameterAllKZeroPNT
public import Collatz.SharpHalfMillionFloorEvenGapsEighteenAndThreeBlockBalancedAnnihilationZeroPNT
public import Collatz.UniversalProfiniteMersenneAndFiveXPlusOneGraphDensity
public import Collatz.WallOnePositiveDisplacedCollisionDualAffineWalkTwoAdicTrapAndBellmanBarrier
public import Collatz.UnrestrictedBalancedBlockWeightSandwichArbitraryVMWaveAndExactBinaryCarryConservationAllKZeroPNT
public import Collatz.WallOneThreeLineShiftBlowupFractionalMomentContractionDyadicFloorAndBarrierThirteen
public import Collatz.GrandFullAdelicCollatzMersenneAndFiveXPlusOneGraphDensity
public import Collatz.TwoSidedMultiMillionFloorEvenGapsTwentyTwoAllKBlockTowerAndThreeBlockDivisibilityZeroPNT
public import Collatz.UniversalCycleToAdelicLockOddDepthStrataIncompletenessAndPxCollapse
public import Collatz.DualBaseTwoForwardAndBaseThreeBackwardStrictDAGAllOrbitEscapeAllKZeroPNT
public import Collatz.WallOneZeroCutoffShellCancellationExcursionSchurOperatorAndMultiPathShiftBlowup
public import Collatz.UniversalGcdFiveTwoCircuitAnnihilationEvenSKFactorizationAndFourBlockBalancedZeroPNT
public import Collatz.UniversalCycleStoppingTimeLockAndGrandSixDimensionalAdelicDensity
public import Collatz.UniversalBaseTwoPowBAndBinaryZeroBitStrictDAGAllOrbitEscapeAllKZeroPNT
public import Collatz.UniversalTwoDimensionalAdelicTransferOperatorMonodromyTowerSplitAndSpectralGapDichotomy
public import Collatz.WallOneDirichletEnergyAmenabilityBarrierSeventeenSharpLqTwoCriticalityAndShiftSubTwoBlowup
public import Collatz.UniversalAllMCircuitCyclotomicWeightedDropRhoBalancedAndEvenKEqualDropZeroPNT
public import Collatz.UniversalThreeDimensionalAdelicTransferOperatorOddDepthClosedGapAndScalarQuotientCollapse
public import Collatz.UniversalAllMQmCyclotomicSharpFiftyFiveFortyNineAndAntiOrderAnnihilationZeroPNT
public import Collatz.WallOneTwoDirichletMultiplicativeParsevalThreeAdicJacobiHadamardPolarAndUnconditionalL2ToLinf
public import Collatz.UniversalAllMExpandingCountAntiOrderReverseAntiOrderAndSharpTwentySixCyclotomicZeroPNT
public import Collatz.HighBaseSignedTwoPowBForwardStrictDAGAllOrbitEscapeAllKZeroPNT
public import Collatz.UniversalFixedStepL2AmenabilityObstructionFixedPointCyclePerronLawAndTowerOrthogonality
public import Collatz.UniversalSignedBaseTwoPowBForwardStrictDAGAllOrbitEscapeAllKZeroPNT
public import Collatz.UniversalQSpacedRootCollapseAndSharpMinusDropBernoulliTwoThreeCircuitConesZeroPNT
public import Collatz.UniversalBackwardSignedBaseThreePowBStrictDAGAllOrbitEscapeAllKZeroPNT
public import Collatz.WallOneThreeAdicStationaryPhaseClosedFormTwoStepSemigroupCubicAiryGaussAndUniversalPhaseDiagram
public import Collatz.UniversalExactGramSingularValuesTwoStepPoincareSpectralGapAndPartialLockBQuotientReduction
public import Collatz.UniversalForwardWNAFStrictDAGAllOrbitEscapeAllKZeroPNT
public import Collatz.UniversalRFiveTwoFortyTwoUpgradeHybridRhoRaneyAndNonPeriodicRCExpandingRunsZeroPNT
public import Collatz.UniversalFractionalResonanceNegativeLogRKillsAndNearCeilingRigidityConesZeroPNT
public import Collatz.UniversalPairwiseNormSharpPoincareKStepDyadicSuperPoincareAndThreeDimPartialLockB
public import Collatz.WallOneTwoAdicInjectivityEquiDiagonalPolarIsometryTwoStepFrobeniusAndGeometricBlockHadamardL4Crush
public import Collatz.UniversalBackwardTNAFStrictDAGAllOrbitEscapeAllKZeroPNT
public import Collatz.UniversalPropagatedDropBonusAllMCircuitsThreeMillionRKillsAndExactMinusDropFreezingZeroPNT
public import Collatz.HighWidthForwardWNAFSevenExactMinimaxAndAnalyticalBoundsZeroPNT
public import Collatz.UniversalArbitraryCyclicSignaturePropagatedDropBonusOneBillionRKillsZeroPNT
public import Collatz.WallOneGeneralBaseShiftDichotomyPoissonParsevalBridgeModThreeMartingaleTelescopingAndExactShellConservation
public import Collatz.UniversalAllPrimeWeightedMarkovL2PiPoincareSchurFiberAndBaseTwoPowLDyadicSuperPoincare
public import Collatz.CosmicTwoPowTwoFiftySixBackwardTNAFThreeExactMinimaxAndAnalyticalBoundsZeroPNT
public import Collatz.UniversalSevenEightySevenBootstrapSixtyThreeBillionAndLowEExactBonusZeroPNT
public import Collatz.SixtyFourBitQuintillionBackwardTNAFFourDoubleExactMinimaxZeroPNT
public import Collatz.WallOneUniversalMAdicLqCriticalitySubL2MersenneSeparationFixedPointSpikeAndExactTwoStepTransferDecoupling
public import Collatz.UniversalRNinetyFourQuattuordecillionBootstrapSixQuintillionUnrestrictedAndLowEZeroPNT
public import Collatz.UniversalAllPrimeExactCharpolyFactorizationAndSchurGirkoBulkGapOnWeightedMarkov
public import Collatz.OneTrillionWeightThreeBackwardTNAFTwoDoubleExactMinimaxZeroPNT
public import Collatz.UniversalSixteenDigitLogMultiOctillionUnrestrictedAndEFourFiveExactBonusZeroPNT
public import Collatz.UniversalTwentyFourDigitLogTailSumPolynomialBonusMultiTredecillionAndESixZeroPNT
public import Collatz.UniversalAllPrimeL2PiHouseholderUnitaryBlockTriangularNormTransferAndZeroRenormingGeometricContraction
public import Collatz.WallOneExactPolarGramPoissonOperatorShellProductCausalControlAndBarrierTwentyTwo
public import Collatz.OneMillionWeightFiveBalancedTernaryDoubleExactMinimaxZeroPNT
public import Collatz.ZeroVCapForwardWNAFEightPackedBSTExactMinimaxZeroPNT
public import Collatz.UniversalRThreeHundredSixGoogolFortySixBootstrapAndESevenExactSexticZeroPNT
public import Collatz.UniversalAllPrimeArrowheadPSDTwoStepQuantitativeL2PiPoincareAndFourWayCRTSplitting
public import Collatz.UniversalForwardWNAFCapTransitionWeightFiveAndFourThreeExactMinimaxZeroPNT
public import Collatz.UniversalBinaryTernaryCarryIsolationGapShrinkageAndInfiniteGapAcyclicityZeroPNT
public import Collatz.UniversalZeroCensusTwoThreeSmoothSUnitQuadraticReciprocityAndRationalRealizationZeroPNT
public import Collatz.UniversalAllWidthThreeXGapExpansionPhaseTransitionAndTernaryMagnitudeDualityZeroPNT
public import Collatz.WallOneUniversalMAdicMUBPolarIsometryBarrierTwentyFourAndHilbertSchmidtShellContraction
public import Collatz.UniversalAllPrimeZeroLockThreeStepL2PiPoincareFourierParallelogramAndDeterministicTwoAdicBridge
public import Collatz.UniversalZeroCensusPAdicLTEDoubleDivisibilitySandwichCarryAutomatonAndExcessZeroPNT
public import Collatz.UniversalTernaryPhaseTransitionAndAllLengthCollatzCycleGapDiameterZeroPNT
public import Collatz.UniversalBinaryZeroRunHammingWeightAndTernaryBackwardCycleBoundsZeroPNT
public import Collatz.WallOneIsometryResolventAllLagFiveSeventhsToNineSeventhsAndAllKIdentityLockDichotomy
public import Collatz.UniversalZeroCensusTwoSidedOmegaCyclotomicPrimePowerValleyTableAndThreeCircuitZeroPNT
public import Collatz.UniversalLogTwoThreeOneRunBitRunsAndThreeXPlusMinusOneDualityZeroPNT
public import Collatz.UniversalNineFourthsTrailingZerosAndAllOddQCollatzRunEntropyZeroPNT
public import Collatz.UniversalAllOddTwoAdicMahlerBitFlipUniquePAdicContinuityAndMersenneConjugacyTheory
public import Collatz.WallOneThreePhaseBoxLqDiagramBarrierThirtyLOneDipoleAndThreeAdicFourierBarriersThirtyOneThirtyThree
public import Collatz.UniversalParametricZeroRunCollapseGlobalBitRunsPopcountAndMersenneQEntropyZeroPNT
public import Collatz.UniversalZeroCensusTwoAdicPhiConjugacyHalfWeightSandwichUltrametricAndOrderLockZeroPNT
public import Collatz.UniversalSignedWNAFGapCollapseAndRationalTwoAdicCycleRepulsionZeroPNT
public import Collatz.UniversalGrandKrasikovCollapseNonlinearBarrierAndAnalyticWallOneToWallTwoLqBridge
public import Collatz.UniversalNegativeRationalCycleRepulsionAndDualQXPlusMinusOneTwoAdicTheoryZeroPNT
public import Collatz.UniversalZeroCensusSmoothValleyExclusionsSharpRatioPigeonholeAndPrimeOrderLockZeroPNT
public import Collatz.WallOneCramerRateBarrierThirtyFiveThreeAdicMubCoreBulkFluxAndBarrierTwentyEight
public import Collatz.UniversalTwoAdicOrbitUltrametricSelfRepulsionAndPreperiodicBasinLiftingZeroPNT
public import Collatz.UniversalAllSPowerMeanBellmanZeroLossRuelleDualityAndShatteredKrasikovLqBridge
public import Collatz.UniversalQAdicBackwardCarryIsolationBaseQZeroRunCollapseAndQPopcountZeroPNT
public import Collatz.UniversalZeroCensusCompositeOddModEightValleyExclusionsThreeAdicLawAndPrimePersistenceZeroPNT
public import Collatz.UniversalSimultaneousTwoAdicQAdicRepulsionAndAllWidthQNAFTheoryZeroPNT
public import Collatz.UniversalZeroCensusDualMinusOneSmoothValleysOneThreeModEightExclusionsAndThreeAdicCarryLockZeroPNT
public import Collatz.UniversalOrdQResidueDensityShiftExcessBudgetAndDynamicRatioSandwichZeroPNT
public import Collatz.UniversalAffineQXPlusCCarryIsolationTwoAdicJumpConservationAndTriangularSumLawsZeroPNT
public import Collatz.WallOneFullSpaceFourierFormulaFirstWrapAntiPhaseKStepNormsAndS1ResolventSpectrum
public import Collatz.UniversalZeroCensusAllThreeCoprimeDropThreeValleyDivisibilityPrimePowersAndMasterVThreeSquareZeroPNT
public import Collatz.UniversalPureNatHarmonicProductAMGMWeierstrassEnergyAndModQSquareMarkovBudgetZeroPNT
public import Collatz.UniversalCycleNumeratorConjugacyExtremalSteinerRigidityAndTwoAdicQAdicDecodingZeroPNT
public import Collatz.GrandWallOneWallTwoUnificationHaarWaveletBarriers3738AndPythagoreanNineTenths
public import Collatz.UniversalPrimitivePeriodReplicationShiftEnergyAndSimultaneousPairwiseRepulsionZeroPNT
public import Collatz.UniversalDualPrefixBallotDominanceArcProductAmplitudeAndRollingWindowLawsZeroPNT
public import Collatz.WallOnePositiveShellCrossCorrelationTotalCovarianceTenTwentyFirstsAndBellmanBarrierThirtyNine
public import Collatz.UniversalAllRQAdicShiftTailDecodingQKDistinctnessModNineResonanceAndGcdValuationsZeroPNT
public import Collatz.UniversalZeroCensusMixedSmoothValleysDropFiveAllOddDThreeAdicProximityAndOddPrimeLTEZeroPNT
public import Collatz.WallOneT4ResolventUnrollingDeadZoneFixedPointSpikeAndHarnackEntropyBridge
public import Collatz.UniversalBlockRunEigenfunctionTwoQAdicDivisibilityAndAllLZeroRepetitionCeilingsZeroPNT
public import Collatz.ExactZeroErrorDoobHLogSumExpPoissonBridgeBarriers4041AndNinetyThreeHundredths
public import Collatz.UniversalMaximalBlockRunFirstDivergenceValuationJumpAndGlobalProductConservationZeroPNT
public import Collatz.WallOneFixedPointAmplitudeSeriesTripleDeadZoneAndLocalRGTravelingWave
public import Collatz.UniversalZeroCensusPrimePowerCollapseBarriers42And43TwoAdicRootLockAndMinusOneRunLawsZeroPNT
public import Collatz.UniversalTwoShiftDualPeakValleyCouplingOneBlockClosedFormHalfPlaneKillAndBarrier46ZeroPNT
public import Collatz.WallOneT4ResolventL2EnergyLawStratumEightyTwentyAndReciprocalSevenNinthsSandwich
public import Collatz.UniversalAllGammaHarnackShannonMasterSumPinskerBarriers4445AndTimeReversalQL
public import Collatz.UniversalExactDGcdRigidityModPBypassOfBarrier46HalfOrderResonanceAndInfiniteFamilyKillsZeroPNT
public import Collatz.WallOneDeadZoneCollapseCrossCovRGBridgeAndModTwentySevenEngine
public import Collatz.UniversalZeroCensusDenominatorRigidityPrimeAFermatPerfectPowerPellVaryingPPAndSemiprimeZeroPNT
public import Collatz.UniversalAllMBlockTwoShiftClosedFormExactDGcdProductUpperEnvelopeAndTwoBlockCriticalCollapseZeroPNT
public import Collatz.UniversalZeroCensusAllPrimePowerCRTSquareRunsAllQTwoStepSquareClassificationBarrier48AndModFourBudgetZeroPNT
public import Collatz.UniversalAllMCyclicMaxRotationDescentCeilingThreeBlockCollapseFiveBlockBoundAndConstantRunLawsZeroPNT
public import Collatz.UniversalGeneralShiftArgmaxArgminCycleSandwichHercherEliahouProximityAndZeroSieveSmallPeriodKillsZeroPNT
public import Collatz.WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich
public import Collatz.UniversalZeroCensusKleinModEightTwoStepSquareMatrixAllKQRPrimeExclusionsAndInfiniteOddStepPellFamilyZeroPNT
public import Collatz.UniversalAllQPhaseLawWaveletL2HilbertSchmidtSupercontractionAndKLDobrushinBridge
public import Collatz.UniversalZeroCensusThreeStepSquareClassificationFivePeriodicQRFamiliesOneStepModEightKillAndValleyModThreeMixedExclusionZeroPNT
public import Collatz.UniversalGeneralShiftWeightConservationLocalValleyCollapseAndDescentSpectrumProximityZeroPNT
public import Collatz.UniversalZeroCensusAllQThreeModFourThreeStepSquareRigidityInfiniteMinusOnePellAndModNineQuadraticOffsetAtlasZeroPNT
public import Collatz.WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty
public import Collatz.FormalBarrier49BretagnolleHuberTriangularWaveletAnnihilationAndZeroLyapunovBridge
public import Collatz.UniversalAllRMultiStepFluxConservationPairSpectrumHarmonicPeakValleyCouplingAndOneValleyRigidityZeroPNT
public import Collatz.UniversalZeroCensusModThreePowRValleyRigidityAllKthPowerCyclotomicNonWieferichCarryLocksAndPrimeFactorizationObstructionsZeroPNT
public import Collatz.UniversalAllRAllMHarmonicBlockSpectrumAllMValleyCarryLiftAndGeneralQOneValleyRigidityZeroPNT
public import Collatz.UniversalZeroCensusSharpLogTwoThreeSandwichConstantValCRTCollapseCarryAutomatonQuarticAndOddPrimePowerOrbitRigidityZeroPNT
public import Collatz.UniversalAllMExactPeakValleyFluxTelescopingAmaxDampeningValleyDepthSpectrumAndR5QuintupleRigidityZeroPNT
public import Collatz.WallOneLlogLEntropyBridgeBarriers51And52AndShiftBulkDoublingResonance
public import Collatz.UniversalZeroCensusSophieGermainCyclotomicPotentialAtlasCompositePowersAndGeneralQMersennePowerAnnihilationsZeroPNT
public import Collatz.UnconditionalPBStationaryPoissonOneHypothesisEntropyKnockoutBarrier52AndZeroTableIntervals
public import Collatz.UniversalAllMAllOddQCarryLiftAutomatonDualProductSuperExponentialLocksGeneralShiftWaveProductAndExactTwoWaveRigidityZeroPNT
public import Collatz.UniversalHeterogeneousAllMProductMonotonicityCoupledModNineModTwentySevenAverageAscentAndTwoThreeWaveHorizonsZeroPNT
public import Collatz.UniversalZeroCensusInfiniteGeneralQXPlusMinusOnePowerClassificationsHigherModuliAndLegendreImpossibilitiesZeroPNT
public import Collatz.WallOneExactBlochDualityBarriers53And54NyquistDriftPhaseLawAndThreeWayBlowup
public import Collatz.UniversalZeroCensusAllRQRAdicOrderAbsorptionHenselEquivalenceDualSignWieferichAndTwoHundredNinetyNineAtlasZeroPNT
public import Collatz.UniversalAllMExactWaveCarryNumeratorOddParityRigidityBalancedWavesAndAllRModThreePowRTowerZeroPNT
public import Collatz.UniversalZeroAscentFloorQAdicValuationConservationAllPrimeOrderTowersAndTwoAdicValleyPeakLawZeroPNT
public import Collatz.ContinuousRayEightySixZeroTableBlowupFiveXPlusOneLInfEntropyAndDualWalkRenewal
public import Collatz.WallOneMellinBarrier57DoobHFisherParadoxBarrier58AndSuperharmonicLInfObstruction
public import Collatz.UniversalZeroCensusGrandUnifiedMultiStepQRAdicHenselEquivalenceSignParityHigherRSeparationAndWieferichEscapeZeroPNT
public import Collatz.UniversalAllMClosedFormDIdentityCompleteModTwentyFourQRTwoCircuitAndTwoPowRAnnihilationsAndAllTwoPowTValleyPeakLawZeroPNT
public import Collatz.UniversalAllQEightClassQRCompositeMCoprimeCollapseThreeSmoothAnnihilationAndValleyQAdicTwoAdicDualityZeroPNT
public import Collatz.WallOnePhaseTwistedWalkBarriers60To62TwoStepKernelP2AndL2pFourierDecay
public import Collatz.UniversalZeroCensusUnbalancedThreeFourFiveCircuitCosetKillsAndExponentialGeneralQPeakPowerAtlasesZeroPNT
public import Collatz.UniversalTwoAdicLayerTrichotomyHigherTwoPowRMultiPrimeKillsAndReducedTCircuitProductConservationZeroPNT
public import Collatz.ExactTwoAdicIFSSeparationShiftPigeonholeGarsiaEntropicDoublingAndBarrier59
public import Collatz.UniversalGeneralPrimeRAdicLayerTrichotomyCubicQuinticKillsAndReducedTHarmonicAMGMDualityZeroPNT
public import Collatz.UniversalCompositeMMultiPrimeSafePrimeSemiBalancedBlockReductionAndThreeAdicReducedTLTELocksZeroPNT
public import Collatz.UniversalZeroCensusInfiniteEisensteinPentagonalAndCompositeQDualPeakPowerLawsZeroPNT
public import Collatz.UniversalExponentialTwoQAdicCRTPinningSignTwinDualityOneWaveSqueezeAndCRTVsProductClashZeroPNT
public import Collatz.WallOneRuzsaEntropicCalculusConditionalFiberDoublingAndFiveXPlusOneDeficit
public import Collatz.ZeroTableContinuousRayNinetyOneFiveThreeXPlusOneAndFiftyThreeFiveXPlusOneBellmanEngine
public import Collatz.UniversalZeroCensusGrandUnifiedAllPrimeCyclotomicNormSharpGaussianAndSharpEisensteinUnbalancedCircuitKillsZeroPNT
public import Collatz.UniversalModTwentyFourCRTLowerBoundTowerBernoulliSlopeBarrierAndInfiniteTwoWaveSqueezeZeroPNT
public import Collatz.UniversalUncappedMasterSurplusDensityCeilingsGeneralQMultiTierAndInfiniteThreeWaveDirectSumCollapseZeroPNT
public import Collatz.UniversalZeroCensusUnequalAndFullSubgroupMixedDescentCyclotomicNormAndRationalGramHadamardKillsZeroPNT
public import Collatz.WallOneConditionalChiSqLagrangeDropDoobHOperatorAndBarrier63
public import Collatz.UniversalModSeventyTwoTwoSixteenCRTTowerFourTierSubFiftyPercentCeilingsAndAllMWindowCollapseZeroPNT
public import Collatz.UniversalSubspaceCompressionMeanFieldCeilingSevenXPlusOneAndZeroTableNinetyThreeFiftyFiveFrontier
public import Collatz.UniversalBinaryPopcountConservationSignDualitySubThirtyPercentCRTCeilingsAndAllOddQModEightQSquareZeroPNT
public import Collatz.WallOneBarriers65And66SixtyFourXPlusTwentyOneWaveAndSuperExponentialL1DobrushinCollapse
public import Collatz.WallOneToWallTwoExactPointwisePlugInSixThresholdHierarchyAndZeroBellmanFrontier
