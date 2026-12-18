"""Build the self-contained comparison from the corresponding library definitions."""
from pathlib import Path
import json, re
repo = Path(__file__).resolve().parents[1]
lib = repo/'SpatialRelaxation'
def read(mod):
    return (lib/(mod+'.lean')).read_text(encoding='utf8')
def save(file,s):
    (repo/file).write_text(s.strip()+'\n',encoding='utf8',newline='\n')
header="""/-!
# Global attraction and uniform relaxation in complex-balanced reaction–diffusion systems

Can a finite-entropy solution approach a boundary equilibrium when every siphon is
seeded? Which families converge uniformly? The concentrations have an initial trace,
a measurable space-time version and a continuous L¹ representative. Only the last
one has a prescribed value at every time. Space integrals use normalized volume.

* Theorems 1.1 and 1.2 treat existence, attraction, eventual support and uniformity.
* Section 5 gives the static rate, sharp diagonal envelope and matching perturbations.
* The classical consequence uses the scalar Green formulation of the Neumann equation.

**What is not stated here.** The proof library also proves the entropy and barrier
estimates, the two asymptotic expansions and the worked interval estimates. The
finite-volume comparisons, physical parameter choices and historical discussion are
not formalized. Classical existence and geometric derivation of Green's identity
are outside the claims.
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped ContDiff NNReal ENNReal
"""
defs=['namespace SpatialRDAttractor']
def add(s):
    defs.append(s)
def take(mod,name,doc=None):
    src=read(mod)
    m=re.search(r'^(?:noncomputable )?(?:def|structure|abbrev) '+re.escape(name)+r'(?=\s)',src,re.M)
    assert m,(mod,name)
    body=src[m.start():].split('\n\n')[0].strip()
    if not doc:
        before=src[:m.start()].rstrip()
        assert before.endswith('-/'),(mod,name)
        doc=before[before.rindex('/--')+3:-2].strip()
    add('/-- '+doc+' -/\n'+body)
take('Network','Network')
add('namespace Network\nvariable {S I : Type*} [Fintype S] [Fintype I]')
take('Network','monomial')
add('variable (N : Network S I)')
for name in 'flux field Balanced Invariant SameClass'.split():take('Network',name)
add('end Network\n\nnamespace Network\nvariable {S I : Type*} (N : Network S I)')
for name in 'Siphon Seeded Enabled ClosedSupport closure'.split():take('Seed',name)
take('ActiveNetwork','active')
add('end Network')
take('Entropy','rel','Relative entropy of one concentration. At zero this equals q.')
add('section\nvariable {S I : Type*} [Fintype S] [Fintype I]')
take('Entropy','entropy','Sum of the relative entropies over all species.')
take('Dissipation','extendedCost','Closed-cone reaction cost, infinite when a is positive and b vanishes.')
add('namespace Network\nvariable (N : Network S I)')
take('Dissipation','extendedDissipation','Sum of directed costs weighted by the equilibrium fluxes.')
add('end Network\nend\n\nnamespace Entry')
take('SobolevDefs','domainMeasure')
add('section\nvariable {K : Type*} [Fintype K] [DecidableEq K]')
for name in ['coordGradient','SobolevGradient']:take('SobolevDefs',name)
add('end\n\nsection\nvariable {S K Ω : Type*} [Fintype K] [MeasurableSpace Ω]')
take('SobolevDefs','RootGradientLaw')
add('end\n\nvariable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E]')
take('WindowStar','LipschitzBoundary')
take('EulerCylinder','cylMeasure','Product of time measure on [0,T) and normalized spatial volume.')
take('TensorBoundCore','Elliptic')
for name in 'gradient diffusion rate WeakIdentity'.split():take('Weak',name)
take('Restart','AverageData')
take('SpatialFlow','SpatialFlow')
add('namespace SpatialFlow\nsection\nvariable (f : SpatialFlow S n)')
take('SpatialFlow','Admitted')
take('SpatialFlow','energy','Relative entropy of the measurable profile at time t.')
add('end')
take('UniformDistance','distanceTo','Summed L¹ error of the measurable profile at time t.')
take('LocalCaps','Slice','Nonnegative measurable profile with finite mass in each component.')
take('StrongRepresentative','DriftBound')
take('StrongRepresentative','Represents','Continuous L¹ trace with the prescribed initial value, agreeing almost everywhere in time.')
take('FaceAttraction','FaceEquilibrium')
take('FlowFailure','Margin','Every siphon initially has mass at least γ.')
add('end SpatialFlow')
take('UniformCriterion','SeedMargin','One strictly positive lower bound works for every mean and every siphon.')
take('UniformCriterion','UniformFamily')
take('NeumannEvolution','spatialDiagonal','Isotropic diffusion with species-dependent diffusivities.')
take('BudgetLimit','totalLoss')
take('NeumannQuadratic','sliceLoss','Spatial integral of the total dissipation for diagonal diffusion.')
take('QuotientRay','QuotientSlice','Compatible profile with finite entropy and Sobolev square roots.')
take('QuotientSharp','StaticQuotient','Limiting infimum of loss divided by entropy near q, with positive recovery profiles.')
take('JordanGlobal','SpatialFlow.HasEnvelope','Bounds for entropy and L¹ error at every nonnegative time on the continuous representative.')
take('ClassicalGreen','ClassicalGreen')
add('namespace SpatialFlow')
take('StrongAttraction','TailBound','A finite-entropy trace whose entropy and summed L¹ error are both below ε.')
add('end SpatialFlow')
# Keep well-definedness proofs local to the three dependent definitions.
def sharp_local(proofs):
    """Inline the library proofs as local facts, leaving only comparison theorems public."""
    import textwrap
    signature, body = defs.pop().replace(' where\n', ' :=\n  {\n', 1).split(' :=\n', 1)
    if body.startswith('  {\n'):
        body = '  {\n' + textwrap.indent(body[4:], '  ') + ' }'
    local = []
    for mod, name in proofs:
        proof = 'have '+name+' '+read(mod).split('theorem '+name+' ',1)[1].split('\n\n',1)[0].strip()
        local.append(textwrap.indent(proof,'  '))
    result = signature+' := by\n' + '\n'.join(local) + '\n  exact ' + body[2:]
    for _, name in proofs:
        result = result.replace('N.'+name,name)
    defs.append(result)

add('end Entry\nnamespace Network\nnoncomputable section\nvariable {S I : Type*} [Fintype S]')
take('Spectral','complexPair')
add('variable (N : Network S I)')
for name in ['scaledChange','jumpPair','normalMode','meanMode']:
    take('Spectral',name)
take('JordanRestriction','modeSpace','Complex mode space. Conservation laws constrain the zero frequency only.')
sharp_local([('NeumannRayleigh','meanMode_smul'),('JordanRestriction','compatible_add')])
defs[-1] = defs[-1].replace('N.compatible_scale','meanMode_smul').replace('compatible_add {q x y','compatible_add {x y')
# Use the forward equality explicitly. Reversing a simp rule here generates
# a private, module-qualified lemma with a different name in each export.
defs[-1] = defs[-1].replace('sub_eq_add_neg,← neg_mul]', 'sub_eq_add_neg,negProduct]').replace(
    '      simp only [Pi.smul_apply,smul_eq_mul,Complex.mul_re',
    '      have negProduct (a b : ℝ) : -(a*b) = -a*b := (neg_mul a b).symm\n'
    '      simp only [Pi.smul_apply,smul_eq_mul,Complex.mul_re')
take('NeumannProjector','meanProjection','Orthogonal projection onto compatible mean displacements.')
sharp_local([('Spectral','jumpPair_sum'),('NeumannRayleigh','meanMode_smul'),('NeumannMean','mean_decompose'),
             ('NeumannProjector','projection_unique'),('NeumannProjector','meanProjection_exists')])
defs[-1] = defs[-1].replace('have meanMode_smul {x','have meanMode_smul {q x')
add('variable [Fintype I]')
take('Spectral','reactionOp')
take('SpectralMinimum','complexBlock')
take('SpectralMinimum','modeSpectrum')
take('JordanRestriction','modeEnd','Restriction of the complex reaction and diffusion operator to admissible modes.')
sharp_local([('Spectral','jumpPair_sum'),('Spectral','pair_sum'),('Spectral','reactionOp_image'),
             ('SpectralMinimum','complexBlock_real'),('SpectralMinimum','complexBlock_imaginary'),
             ('JordanRestriction','complexBlock_mem_modeSpace')])
defs[-1] = defs[-1].replace('    rw [N.mem_modeSpace]\n','')
add('end\nend Network\nnamespace Entry\nnoncomputable section\nvariable {n : ℕ} {U : Set (Fin n → ℝ)}')
add('section\nvariable (U : Set (Fin n → ℝ))')
take('NeumannForm','DomainL2','Real square-integrable functions with normalized spatial volume.')
take('NeumannForm','JetL2','Hilbert product of one value and its spatial derivative components.')
# Define the restriction before the closure proofs. This gives the
# continuous-addition witness in the L² product a stable export name.
add('''/-- Restrict the value projection to a subspace of the jet space. -/
def restrictJetValue (P : Submodule ℝ (JetL2 U)) : P →L[ℝ] DomainL2 U :=
  (WithLp.fstL 2 ℝ _ _).comp P.subtypeL''')
# Give the three submodule laws explicit, stable names.
take('NeumannForm','smoothJets')
head,body=defs.pop().split('  carrier := ',1)
carrier,body=body.split("  zero_mem' := ",1)
zero,body=body.split("  add_mem' := ",1)
addition,scale=body.split("  smul_mem' := ",1)
add("/-- Values and first derivatives of ambient C¹ functions. -/\ndef smoothJetSet : Set (JetL2 U) := "+carrier.rstrip())
add("theorem jetZero : (0 : JetL2 U) ∈ smoothJetSet U := "+zero.rstrip())
add("theorem jetAdd {v w : JetL2 U} : v ∈ smoothJetSet U → w ∈ smoothJetSet U → v+w ∈ smoothJetSet U := "+
    addition.replace("rintro v w","rintro").rstrip())
add("theorem jetScale (r : ℝ) {v : JetL2 U} : v ∈ smoothJetSet U → r • v ∈ smoothJetSet U := "+
    scale.replace("rintro r v","rintro").rstrip())
add(head+"  carrier := smoothJetSet U\n  zero_mem' := jetZero U\n  add_mem' := jetAdd U\n  smul_mem' := jetScale U")
for name in ['neumannForm','formInclusion']:
    take('NeumannForm',name)
defs[-1]=defs[-1].replace('(WithLp.fstL 2 ℝ _ _).comp (neumannForm U).subtypeL',
                          'restrictJetValue U (neumannForm U)')
add('end')
take('NeumannBasis','NeumannBasis')
add('section\nvariable {V : Type*} [AddCommGroup V] [Module ℂ V]')
take('JordanIndex','jordanSize')
add('end\nvariable {S E : Type*} [Fintype S]\nnamespace NeumannBasis\nvariable (N : Network S E) (q : S → ℝ) (b : NeumannBasis U)')
take('NeumannOrient','orientation','Sign of the normalized constant eigenfunction.')
take('NeumannOrient','coordinateMap')
take('ProfileShape','shapeSign','Choose the sign that orients the constant eigenfunction toward one.')
take('SharpSeed','seedData')
add('end NeumannBasis\nvariable [Fintype E]')
take('JordanBootstrap','SharpBand')
take('SharpLower','AttainsRate','Matching late-time lower bounds in L¹ and entropy for every continuous representative.')
add('end')

add('end Entry\nend SpatialRDAttractor')
common="""namespace SpatialRelaxation

open SpatialRDAttractor SpatialRDAttractor.Entry SpatialRDAttractor.Entry.SpatialFlow

variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {lo hi Z B γ : ℝ} {q d r : S → ℝ} {M : Set (S → ℝ)} {f : SpatialFlow S n}
    {u₀ : (Fin n → ℝ) → S → ℝ}
    {u V : ℝ → (Fin n → ℝ) → S → ℝ}
    {A : ℝ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ}
    {b : ℝ → (Fin n → ℝ) → Fin n → ℝ}"""
items=[]
def select(mod,name,args,doc,scope=''):
    src=read(mod)
    stmt='theorem '+name+src.split('theorem '+name,1)[1].split(' := by',1)[0]
    items.append((mod,name,'/-- '+doc+' -/\n'+stmt,'SpatialRDAttractor.Entry.'+scope+name+' '+args))
select('PrescribedExistence','prescribed_existence','op bd conn lip hr hl lh ma ell mb hb div mi ini fin',
    """**Theorem 1.1, existence.** Prescribe a measurable uniformly elliptic tensor and
a bounded drift annihilating ambient gradients. For unseeded data a solution
can be chosen to remain on a proper closed face.""")
select('StrongAttraction','seeded_attraction','op bd conn lip hr hl hh data mi ini fin nn grad dr hs',
    """**Theorem 1.1, seeded data.** The compatible positive equilibrium is unique.
Every solution converges to it in entropy and L¹ at ordinary times on
its continuous representative and at almost every late time on the raw profile.""",'SpatialFlow.')
select('ActiveRestart','active_attraction','op bd conn lip hr hl hh data mi ini fin nn grad dr',
    """**Theorem 1.1, eventual support.** After stabilization, the restart mean
selects the unique equilibrium in the active class. The support may exceed
the least closed support of the initial data.""",'SpatialFlow.')
select('PrescribedCriterion','prescribed_criterion','op bd conn lip hq hl lh ma ell mb hb div hb₀ hm',
    """**Theorem 1.2.** For each fixed admissible tensor and drift, a common
positive seed margin is necessary and sufficient separately for uniform
entropy relaxation and uniform L¹ convergence over the given means.""")
select('StrongAttraction','uniform_attraction','op bd conn lip hq hl hh hb hg ep',
    """**Theorem 1.2, common time.** With a common positive seed margin and
entropy budget, one time works for both errors and every admitted trajectory,
including varying coefficients. No common drift bound enters that time.""",'SpatialFlow.')
select('TensorRateGlobal','tensor_exponential','hn op bd conn lip hq hl hh hd',
    """**Section 5.1, static entropy rate.** The limiting static quotient gives an exponential
entropy bound and half the exponent in L¹. For arbitrary tensors use the
ellipticity floor in the quotient. Diagonal diffusion permits its actual values.""")
select('JordanEnvelope','sharp_envelope','hn op bd conn lip hq hl lh hd',
    """**Theorem 5.1, upper bounds.** For fixed diagonal diffusion without drift, the slowest compatible
Neumann modes and their largest Jordan blocks determine a common upper
envelope. It is uniform for a fixed seed margin and scales with the
amplitude of sufficiently small perturbations.""")
select('SharpAttainment','sharp_attainment','hn op bd conn lip hq hl lh hd',
    """**Theorem 5.1, sharpness.** A single Neumann mode gives arbitrarily small positive perturbations
attaining the spectral exponent and polynomial degree. Solutions exist
for these traces and all admitted solutions with these traces and
coefficients obey matching upper and lower bounds.""")

select('ClassicalGreenSup','classical_green_sup','hn h op bd conn lip hr hl lh hd init',
    """**Classical consequence of Theorems 1.1 and 5.1.** Start strictly positive
on the closure and assume the scalar Neumann Green identities and regularity
in ClassicalGreen. The original concentrations converge in entropy and L¹ to the
unique compatible positive equilibrium. A global range bound also gives the
spectral upper bound pointwise from time one, without a positive lower bound.""")
# Compile the comparison definitions in the same order in both files. Separate
# library modules can otherwise give auxiliary proofs different exported names.
# Only declarations whose compiled forms already agree are reused directly.
shared = set("""Network monomial flux field Balanced Invariant SameClass Siphon
Seeded Enabled ClosedSupport closure active rel entropy domainMeasure coordGradient
LipschitzBoundary cylMeasure Elliptic diffusion SpatialFlow energy
distanceTo DriftBound FaceEquilibrium Margin SeedMargin spatialDiagonal
scaledChange jordanSize""".split())
pattern = re.compile(r'^(?:noncomputable )?(?:def|structure|abbrev) ([\w.]+)',re.M)
names = {m[1].split('.')[-1] for part in defs for m in pattern.finditer(part)}
assert shared <= names
rename = {n:n+'Spec' for n in names-shared}
rename.update(AverageData='TrajectoryData', Admitted='Admissible', ClassicalGreen='GreenSolution',
              NeumannBasis='SpectralBasis', SharpBand='SpectralBand')
def spec(text):
    # Preserve ordinary prose while updating references to Lean identifiers.
    def token(m):
        word=m[0]
        if word.startswith('/--'):
            return re.sub(r'\b[A-Z]\w+\b',lambda w:rename.get(w[0],w[0]),word)
        return rename.get(word,word)
    return re.sub(r'/--.*?-/|\b\w+\b',token,text,flags=re.S)

# The data conversions just copy the fields, including every regularity proof.
bridge = """
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {lo hi B : ℝ}
    {A : ℝ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ}
    {b : ℝ → (Fin n → ℝ) → Fin n → ℝ}
    {u₀ : (Fin n → ℝ) → S → ℝ} {u V : ℝ → (Fin n → ℝ) → S → ℝ}
    {p : ℝ → (Fin n → ℝ) → Fin n → S → ℝ} {μ : Measure (Fin n → ℝ)}

theorem trajectoryData_iff :
    TrajectoryData μ N A b u₀ u p lo hi ↔ AverageData μ N A b u₀ u p lo hi :=
  ⟨fun x => ⟨x.weak, x.bounded, x.mu, x.mp, x.ma, x.ell, x.energy⟩,
   fun x => ⟨x.weak, x.bounded, x.mu, x.mp, x.ma, x.ell, x.energy⟩⟩

theorem admissible_iff {f : SpatialFlow S n} :
    f.Admissible U N q lo hi B ↔ f.Admitted U N q lo hi B :=
  ⟨fun x => ⟨trajectoryData_iff.mp x.data, x.mi, x.ini, x.fin, x.nn, x.grad, x.initial_bound, x.cls⟩,
   fun x => ⟨trajectoryData_iff.mpr x.data, x.mi, x.ini, x.fin, x.nn, x.grad, x.initial_bound, x.cls⟩⟩

theorem GreenSolution.toClassical (x : GreenSolution U N d u V) : ClassicalGreen U N d u V :=
  ⟨x.cu, x.cv, x.cx, x.cg, x.dt, x.nn, x.green⟩

noncomputable def NeumannBasis.toSpectral (b : NeumannBasis U) : SpectralBasis U :=
  ⟨b.ι, b.e, b.μ, b.w, b.nonneg, b.value, b.weak, b.finite, b.zero, b.freq_zero, b.constant, b.others⟩

end SpatialRDAttractor.Entry
""".strip()

def discharge(name, pr):
    if name=='prescribed_existence':
        return 'simp only [trajectoryData_iff]\n  exact '+pr
    if name in ('seeded_attraction','active_attraction'):
        return 'exact '+pr.replace(' data ', ' (trajectoryData_iff.mp data) ')
    if name=='prescribed_criterion':
        return 'simp only [UniformFamilySpec, admissible_iff]\n  exact '+pr
    if name in ('uniform_attraction','tensor_exponential'):
        return 'simp only [admissible_iff]\n  exact '+pr
    if name in ('sharp_envelope','sharp_attainment'):
        return ('simp only [admissible_iff]\n  obtain ⟨basis, band, h⟩ := '+pr+
                '\n  exact ⟨basis.toSpectral, band, h⟩')
    assert name=='classical_green_sup'
    return ('obtain ⟨q₀, hq, hc, hz, hu, he, hd₁, basis, band, hrest⟩ := '+
            pr.replace(' hn h ', ' hn h.toClassical ')+
            '\n  exact ⟨q₀, hq, hc, hz, hu, he, hd₁, basis.toSpectral, band, hrest⟩')

def generate(solution=False):
    head='module\n\npublic import Mathlib\n'
    if solution:head+=''.join('public import SpatialRelaxation.'+m+'\n' for m in dict.fromkeys(i[0] for i in items))
    head+='\n@[expose] public section\n'
    parts=[head+('\nopen MeasureTheory Real Set Filter Topology Metric\nopen scoped ContDiff NNReal ENNReal' if solution else '\n'+header.rstrip())]
    for part in defs:
        match = pattern.search(part)
        if solution and match and match[1].split('.')[-1] in shared:
            continue
        parts.append(spec(part))
    if solution:parts.append(bridge)
    parts.append(common)
    for mod,name,stmt,pr in items:
        parts.append(spec(stmt)+' := by\n  '+(discharge(name,pr) if solution else 'sorry'))
    parts.append('end SpatialRelaxation')
    save('Solution.lean' if solution else 'Challenge.lean','\n\n'.join(parts))
    if not solution:
        save('comparator.json',json.dumps(dict(challenge_module='Challenge',solution_module='Solution',
            theorem_names=['SpatialRelaxation.'+i[1] for i in items],permitted_axioms=['propext','Quot.sound','Classical.choice']),indent=2))
if __name__=='__main__':generate()

