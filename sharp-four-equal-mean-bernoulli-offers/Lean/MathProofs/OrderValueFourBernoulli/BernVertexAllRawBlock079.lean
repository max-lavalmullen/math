import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r111010100 : BernAllVtxCert := (.splitP .sym (.splitQ (.splitZ (.vertex 653784575) (.splitE (.splitP .sym (.splitQ (.vertex 670564351) .sym)) (.splitP .sym (.vertex 599653887)))) .sym))
theorem AllVertexPart_r111010100 : eq4AllCover ⟨⟨211106232532992,246290604621824⟩,⟨140737488355328,211106232532992⟩,⟨211106232532992,281474976710656⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r111010100 _ (by decide +kernel)
#print axioms AllVertexPart_r111010100
private def cert_AllVertexPart_r111010101 : BernAllVtxCert := (.splitP .sym (.splitQ (.splitZ (.vertex 649461247) (.vertex 599653887)) .sym))
theorem AllVertexPart_r111010101 : eq4AllCover ⟨⟨246290604621824,281474976710656⟩,⟨140737488355328,211106232532992⟩,⟨211106232532992,281474976710656⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r111010101 _ (by decide +kernel)
#print axioms AllVertexPart_r111010101
end FourBernoulliIntervals
