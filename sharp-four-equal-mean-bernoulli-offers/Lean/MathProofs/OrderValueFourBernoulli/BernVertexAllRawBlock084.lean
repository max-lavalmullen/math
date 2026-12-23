import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r111011100011 : BernAllVtxCert := (.splitE (.splitP .sym (.splitQ (.splitZ (.vertex 460584959) (.vertex 2608592895)) .sym)) (.splitP .sym (.splitQ (.splitZ (.vertex 3145725951) (.vertex 2340026367)) .sym)))
theorem AllVertexPart_r111011100011 : eq4AllCover ⟨⟨211106232532992,246290604621824⟩,⟨211106232532992,246290604621824⟩,⟨246290604621824,281474976710656⟩,⟨35184372088832,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r111011100011 _ (by decide +kernel)
#print axioms AllVertexPart_r111011100011
private def cert_AllVertexPart_r111011100100 : BernAllVtxCert := (.vertex 1425275903)
theorem AllVertexPart_r111011100100 : eq4AllCover ⟨⟨211106232532992,246290604621824⟩,⟨246290604621824,281474976710656⟩,⟨211106232532992,246290604621824⟩,⟨0,35184372088832⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r111011100100 _ (by decide +kernel)
#print axioms AllVertexPart_r111011100100
private def cert_AllVertexPart_r1110111001010 : BernAllVtxCert := (.splitP (.splitQ (.vertex 1576795135) (.splitZ (.vertex 477887487) .sym)) .sym)
theorem AllVertexPart_r1110111001010 : eq4AllCover ⟨⟨211106232532992,228698418577408⟩,⟨246290604621824,281474976710656⟩,⟨211106232532992,246290604621824⟩,⟨35184372088832,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r1110111001010 _ (by decide +kernel)
#print axioms AllVertexPart_r1110111001010
end FourBernoulliIntervals
