import tla2sany.drivers.SANY;
import tla2sany.modanalyzer.SpecObj;
import java.io.*;

/** Reads file paths from stdin, prints "<path> accept|reject" by SANY *parse-level* success. */
public class PVold {
  public static void main(String[] a) throws Exception {
    BufferedReader r = new BufferedReader(new InputStreamReader(System.in));
    PrintStream sink = new PrintStream(new ByteArrayOutputStream());
    String line;
    while ((line = r.readLine()) != null) {
      String file = line.trim();
      if (file.isEmpty()) continue;
      String verdict;
      try {

        SpecObj spec = new SpecObj(file, null);
        SANY.frontEndInitialize(spec, sink); SANY.frontEndParse(spec, sink);
        verdict = spec.parseErrors.isSuccess() ? "accept" : "reject";
      } catch (Throwable t) {
        verdict = "reject";
      }
      System.out.println(file + " " + verdict);
    }
  }
}
